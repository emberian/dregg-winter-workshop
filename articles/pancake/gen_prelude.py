#!/usr/bin/env python3
"""
Generate genuine OpenTheory version-6 proof articles for HOL4's `min` and `bool`
prelude theories (`min.ot.art` and `bool.ot.art`).

Why these prelude articles exist:
  - `min` is HOL4's primitive theory (primitive types `bool`, `->`, `ind`;
    primitive constants `=`, `HOL4.min.==>`, `HOL4.min.@`; primitive equality
    inferences). It has no HOL4 `.sml` script.
  - `bool` (`boolScript.sml`) cannot be logged by HOL4's OpenTheory logging
    kernel because `loggingHolKernel.sml` uses `boolTheory` internally.

Every theorem exported by `min.ot.art` (0 open axioms) and `bool.ot.art` (ONLY
the 13 axioms of `PanZk.HolMeta.BoolDefs.axioms`, verified by `panzk-art --link`
with `BASE` / exit 0 so `LinkFastSem.linkFastSem_bool` applies unconditionally)
is genuinely proved using OpenTheory v6 primitive inferences (`refl`, `sym`,
`trans`, `betaConv`, `appThm`, `absThm`, `eqMp`, `deductAntisym`, `assume`,
`proveHyp`, `subst`, `defineConst`, `defineTypeOp`).
"""

from __future__ import annotations

import os
import sys
from dataclasses import dataclass
from typing import Callable, Dict, FrozenSet, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# Types & Terms (hash-consed immutable ASTs with alpha-invariant equality)
# ---------------------------------------------------------------------------

def ot_quote(name: str) -> str:
    esc = name.replace("\\", "\\\\").replace('"', '\\"')
    return f'"{esc}"'


@dataclass(frozen=True)
class TyVar:
    name: str


@dataclass(frozen=True)
class TyOp:
    name: str
    args: Tuple[Ty, ...]
    prov: str = ""  # non-empty tag for defined type ops in current article


Ty = TyVar | TyOp

BOOL = TyOp("bool", ())
TV_A = TyVar("A")
TV_B = TyVar("B")
TV_C = TyVar("C")


def arr(a: Ty, b: Ty) -> Ty:
    return TyOp("->", (a, b))


def ty_subst(ty: Ty, m: Dict[str, Ty]) -> Ty:
    if isinstance(ty, TyVar):
        return m.get(ty.name, ty)
    return TyOp(ty.name, tuple(ty_subst(a, m) for a in ty.args), ty.prov)


def ty_vars(ty: Ty) -> FrozenSet[str]:
    if isinstance(ty, TyVar):
        return frozenset((ty.name,))
    out: set[str] = set()
    for a in ty.args:
        out.update(ty_vars(a))
    return frozenset(out)


@dataclass(frozen=True)
class Const:
    name: str
    ty: Ty
    prov: str = ""  # tag distinguishing defined constants from undef constants


@dataclass(frozen=True)
class Var:
    name: str
    ty: Ty


@dataclass(frozen=True)
class App:
    f: Tm
    a: Tm
    ty: Ty


@dataclass(frozen=True)
class Abs:
    v: Var
    body: Tm
    ty: Ty


Tm = Const | Var | App | Abs


def tm_ty(t: Tm) -> Ty:
    return t.ty


def app(f: Tm, a: Tm) -> App:
    ft = f.ty
    assert isinstance(ft, TyOp) and ft.name == "->" and len(ft.args) == 2, f"not a function: {f}"
    assert ft.args[0] == a.ty, f"type mismatch in app: expected {ft.args[0]}, got {a.ty}"
    return App(f, a, ft.args[1])


def apps(f: Tm, *args: Tm) -> Tm:
    cur: Tm = f
    for a in args:
        cur = app(cur, a)
    return cur


def lam(v: Var, body: Tm) -> Abs:
    return Abs(v, body, arr(v.ty, body.ty))


def lams(vs: Sequence[Var], body: Tm) -> Tm:
    cur = body
    for v in reversed(vs):
        cur = lam(v, cur)
    return cur


def free_vars(t: Tm) -> FrozenSet[Var]:
    if isinstance(t, Const):
        return frozenset()
    if isinstance(t, Var):
        return frozenset((t,))
    if isinstance(t, App):
        return free_vars(t.f) | free_vars(t.a)
    return free_vars(t.body) - {t.v}


def alpha_key(t: Tm, env: Tuple[Var, ...] = ()) -> tuple:
    if isinstance(t, Const):
        return ("c", t.name, t.prov, t.ty)
    if isinstance(t, Var):
        for i in range(len(env) - 1, -1, -1):
            if env[i] == t:
                return ("b", len(env) - 1 - i, t.ty)
        return ("v", t.name, t.ty)
    if isinstance(t, App):
        return ("a", alpha_key(t.f, env), alpha_key(t.a, env), t.ty)
    return ("l", t.v.ty, alpha_key(t.body, env + (t.v,)), t.ty)


def alpha_eq(a: Tm, b: Tm) -> bool:
    return alpha_key(a) == alpha_key(b)


def fresh_var(base: str, ty: Ty, avoid: FrozenSet[Var]) -> Var:
    cand = Var(base, ty)
    if cand not in avoid:
        return cand
    i = 0
    while True:
        cand = Var(f"{base}_{i}", ty)
        if cand not in avoid:
            return cand
        i += 1


def tm_subst(t: Tm, ty_m: Dict[str, Ty], tm_m: Dict[Var, Tm]) -> Tm:
    # Simultaneous OpenTheory subst: first instantiate types, then replace free vars.
    def inst_ty_only(x: Tm) -> Tm:
        if not ty_m:
            return x
        if isinstance(x, Const):
            return Const(x.name, ty_subst(x.ty, ty_m), x.prov)
        if isinstance(x, Var):
            return Var(x.name, ty_subst(x.ty, ty_m))
        if isinstance(x, App):
            return App(inst_ty_only(x.f), inst_ty_only(x.a), ty_subst(x.ty, ty_m))
        nv = Var(x.v.name, ty_subst(x.v.ty, ty_m))
        # Capture avoidance if type inst collapses a distinct free var onto nv
        return Abs(nv, inst_ty_only(x.body), ty_subst(x.ty, ty_m))

    t1 = inst_ty_only(t)
    if not tm_m:
        return t1

    def subst_vars(x: Tm, m: Dict[Var, Tm]) -> Tm:
        if not m:
            return x
        if isinstance(x, Const):
            return x
        if isinstance(x, Var):
            return m.get(x, x)
        if isinstance(x, App):
            return App(subst_vars(x.f, m), subst_vars(x.a, m), x.ty)
        m2 = {k: v for k, v in m.items() if k != x.v}
        if not m2:
            return x
        body_fvs = free_vars(x.body)
        active = {k: v for k, v in m2.items() if k in body_fvs}
        if not active:
            return x
        rng_fvs: set[Var] = set()
        for v in active.values():
            rng_fvs.update(free_vars(v))
        if x.v in rng_fvs:
            avoid = body_fvs | rng_fvs | set(active.keys())
            nv = fresh_var(x.v.name, x.v.ty, frozenset(avoid))
            active2 = dict(active)
            active2[x.v] = nv
            return Abs(nv, subst_vars(x.body, active2), x.ty)
        return Abs(x.v, subst_vars(x.body, active), x.ty)

    return subst_vars(t1, tm_m)


# ---------------------------------------------------------------------------
# Theorem handle & OpenTheory v6 Article Builder
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Thm:
    hyps: Tuple[Tm, ...]   # deduplicated up to alpha_eq
    concl: Tm
    ref_id: int


def dedup_hyps(hs: Sequence[Tm]) -> Tuple[Tm, ...]:
    seen: set[tuple] = set()
    out: List[Tm] = []
    for h in hs:
        k = alpha_key(h)
        if k not in seen:
            seen.add(k)
            out.append(h)
    return tuple(out)


def remove_hyp(hs: Sequence[Tm], target: Tm) -> Tuple[Tm, ...]:
    tk = alpha_key(target)
    return tuple(h for h in hs if alpha_key(h) != tk)


class OTBuilder:
    def __init__(self) -> None:
        self.lines: List[str] = ["6", "version"]
        self.next_id = 0
        self.tyop_ids: Dict[Tuple[str, str], int] = {}
        self.ty_ids: Dict[Ty, int] = {}
        self.const_ids: Dict[Tuple[str, str], int] = {}
        self.var_ids: Dict[Var, int] = {}
        self.tm_ids: Dict[Tm, int] = {}
        self.exports_count = 0

    def _emit(self, *cmds: str) -> None:
        self.lines.extend(cmds)

    def _store_top(self) -> int:
        i = self.next_id
        self.next_id += 1
        self._emit(str(i), "def", "pop")
        return i

    def _push_ref(self, i: int) -> None:
        self._emit(str(i), "ref")

    def _push_list(self, push_items: Sequence[Callable[[], None]]) -> None:
        for fn in push_items:
            fn()
        self._emit("nil")
        for _ in push_items:
            self._emit("cons")

    def _tyop_ref(self, name: str, prov: str = "") -> int:
        k = (name, prov)
        if k in self.tyop_ids:
            return self.tyop_ids[k]
        assert prov == "", f"defined tyop {name}/{prov} must be registered by defineTypeOp"
        self._emit(ot_quote(name), "typeOp")
        i = self._store_top()
        self.tyop_ids[k] = i
        return i

    def _ty_ref(self, ty: Ty) -> int:
        if ty in self.ty_ids:
            return self.ty_ids[ty]
        if isinstance(ty, TyVar):
            self._emit(ot_quote(ty.name), "varType")
            i = self._store_top()
            self.ty_ids[ty] = i
            return i
        op_id = self._tyop_ref(ty.name, ty.prov)
        arg_ids = [self._ty_ref(a) for a in ty.args]
        self._push_ref(op_id)
        self._push_list([lambda aid=aid: self._push_ref(aid) for aid in arg_ids])
        self._emit("opType")
        i = self._store_top()
        self.ty_ids[ty] = i
        return i

    def _const_ref(self, name: str, prov: str = "") -> int:
        k = (name, prov)
        if k in self.const_ids:
            return self.const_ids[k]
        assert prov == "", f"defined const {name}/{prov} must be registered by defineConst/defineTypeOp"
        self._emit(ot_quote(name), "const")
        i = self._store_top()
        self.const_ids[k] = i
        return i

    def _var_ref(self, v: Var) -> int:
        if v in self.var_ids:
            return self.var_ids[v]
        tid = self._ty_ref(v.ty)
        self._emit(ot_quote(v.name))
        self._push_ref(tid)
        self._emit("var")
        i = self._store_top()
        self.var_ids[v] = i
        return i

    def _tm_ref(self, t: Tm) -> int:
        if t in self.tm_ids:
            return self.tm_ids[t]
        if isinstance(t, Const):
            cid = self._const_ref(t.name, t.prov)
            tid = self._ty_ref(t.ty)
            self._push_ref(cid)
            self._push_ref(tid)
            self._emit("constTerm")
        elif isinstance(t, Var):
            vid = self._var_ref(t)
            self._push_ref(vid)
            self._emit("varTerm")
        elif isinstance(t, App):
            fid = self._tm_ref(t.f)
            aid = self._tm_ref(t.a)
            self._push_ref(fid)
            self._push_ref(aid)
            self._emit("appTerm")
        else:
            vid = self._var_ref(t.v)
            bid = self._tm_ref(t.body)
            self._push_ref(vid)
            self._push_ref(bid)
            self._emit("absTerm")
        i = self._store_top()
        self.tm_ids[t] = i
        return i

    # -- Helper term constructors --

    def eq(self, a: Tm, b: Tm) -> Tm:
        assert a.ty == b.ty, f"eq type mismatch: {a.ty} vs {b.ty}"
        c = Const("=", arr(a.ty, arr(a.ty, BOOL)))
        return apps(c, a, b)

    def dest_eq(self, t: Tm) -> Tuple[Tm, Tm]:
        assert (
            isinstance(t, App)
            and isinstance(t.f, App)
            and isinstance(t.f.f, Const)
            and t.f.f.name == "="
        ), f"not an equality: {t}"
        return t.f.a, t.a

    # -- Primitive OpenTheory v6 inference rules --

    def refl(self, t: Tm) -> Thm:
        tid = self._tm_ref(t)
        self._push_ref(tid)
        self._emit("refl")
        return Thm((), self.eq(t, t), self._store_top())

    def sym(self, th: Thm) -> Thm:
        l, r = self.dest_eq(th.concl)
        self._push_ref(th.ref_id)
        self._emit("sym")
        return Thm(th.hyps, self.eq(r, l), self._store_top())

    def trans(self, a: Thm, b: Thm) -> Thm:
        al, ar = self.dest_eq(a.concl)
        bl, br = self.dest_eq(b.concl)
        assert alpha_eq(ar, bl), f"trans mismatch:\n  {ar}\nvs\n  {bl}"
        self._push_ref(a.ref_id)
        self._push_ref(b.ref_id)
        self._emit("trans")
        return Thm(dedup_hyps(a.hyps + b.hyps), self.eq(al, br), self._store_top())

    def beta_conv(self, redex: Tm) -> Thm:
        assert isinstance(redex, App) and isinstance(redex.f, Abs), f"not a beta redex: {redex}"
        rhs = tm_subst(redex.f.body, {}, {redex.f.v: redex.a})
        rid = self._tm_ref(redex)
        self._push_ref(rid)
        self._emit("betaConv")
        return Thm((), self.eq(redex, rhs), self._store_top())

    def app_thm(self, f_th: Thm, a_th: Thm) -> Thm:
        fl, fr = self.dest_eq(f_th.concl)
        al, ar = self.dest_eq(a_th.concl)
        self._push_ref(f_th.ref_id)
        self._push_ref(a_th.ref_id)
        self._emit("appThm")
        return Thm(dedup_hyps(f_th.hyps + a_th.hyps), self.eq(app(fl, al), app(fr, ar)), self._store_top())

    def abs_thm(self, v: Var, th: Thm) -> Thm:
        for h in th.hyps:
            assert v not in free_vars(h), f"absThm: {v} free in hyp {h}"
        l, r = self.dest_eq(th.concl)
        vid = self._var_ref(v)
        self._push_ref(vid)
        self._push_ref(th.ref_id)
        self._emit("absThm")
        return Thm(th.hyps, self.eq(lam(v, l), lam(v, r)), self._store_top())

    def assume(self, p: Tm) -> Thm:
        assert p.ty == BOOL
        pid = self._tm_ref(p)
        self._push_ref(pid)
        self._emit("assume")
        return Thm((p,), p, self._store_top())

    def eq_mp(self, eq_th: Thm, p_th: Thm) -> Thm:
        l, r = self.dest_eq(eq_th.concl)
        assert alpha_eq(l, p_th.concl), f"eqMp mismatch:\n  {l}\nvs\n  {p_th.concl}"
        self._push_ref(eq_th.ref_id)
        self._push_ref(p_th.ref_id)
        self._emit("eqMp")
        return Thm(dedup_hyps(eq_th.hyps + p_th.hyps), r, self._store_top())

    def deduct_antisym(self, a: Thm, b: Thm) -> Thm:
        self._push_ref(a.ref_id)
        self._push_ref(b.ref_id)
        self._emit("deductAntisym")
        hyps = dedup_hyps(remove_hyp(a.hyps, b.concl) + remove_hyp(b.hyps, a.concl))
        return Thm(hyps, self.eq(a.concl, b.concl), self._store_top())

    def prove_hyp(self, a: Thm, b: Thm) -> Thm:
        self._push_ref(a.ref_id)
        self._push_ref(b.ref_id)
        self._emit("proveHyp")
        hyps = dedup_hyps(a.hyps + remove_hyp(b.hyps, a.concl))
        return Thm(hyps, b.concl, self._store_top())

    def subst(self, th: Thm, ty_m: Dict[str, Ty] | None = None, tm_m: Dict[Var, Tm] | None = None) -> Thm:
        ty_m = ty_m or {}
        tm_m = tm_m or {}
        if not ty_m and not tm_m:
            return th
        ty_items = [(k, self._ty_ref(v)) for k, v in ty_m.items()]
        tm_items = [(self._var_ref(k), self._tm_ref(v)) for k, v in tm_m.items()]

        def push_pair(p1: Callable[[], None], p2: Callable[[], None]) -> None:
            p1()
            p2()
            self._emit("nil", "cons", "cons")

        def push_ty_list() -> None:
            self._push_list([
                lambda n=n, tid=tid: push_pair(lambda: self._emit(ot_quote(n)), lambda: self._push_ref(tid))
                for n, tid in ty_items
            ])

        def push_tm_list() -> None:
            self._push_list([
                lambda vid=vid, tid=tid: push_pair(lambda: self._push_ref(vid), lambda: self._push_ref(tid))
                for vid, tid in tm_items
            ])

        push_pair(push_ty_list, push_tm_list)
        self._push_ref(th.ref_id)
        self._emit("subst")
        nhyps = dedup_hyps([tm_subst(h, ty_m, tm_m) for h in th.hyps])
        nconcl = tm_subst(th.concl, ty_m, tm_m)
        return Thm(nhyps, nconcl, self._store_top())

    def axiom(self, hyps: Sequence[Tm], concl: Tm) -> Thm:
        hids = [self._tm_ref(h) for h in hyps]
        cid = self._tm_ref(concl)
        self._push_list([lambda hid=hid: self._push_ref(hid) for hid in hids])
        self._push_ref(cid)
        self._emit("axiom")
        return Thm(dedup_hyps(hyps), concl, self._store_top())

    def define_const(self, name: str, rhs: Tm) -> Tuple[Const, Thm]:
        assert not free_vars(rhs), f"defineConst {name}: not closed"
        rid = self._tm_ref(rhs)
        self._emit(ot_quote(name))
        self._push_ref(rid)
        self._emit("defineConst")
        # stack: const, thm (top)
        th_id = self._store_top()
        c_id = self._store_top()
        prov = f"cdef:{name}"
        self.const_ids[(name, prov)] = c_id
        c = Const(name, rhs.ty, prov)
        return c, Thm((), self.eq(c, rhs), th_id)

    def define_type_op(
        self,
        name: str,
        abs_name: str,
        rep_name: str,
        tyvars: Sequence[str],
        wit_th: Thm,
    ) -> Tuple[str, Const, Const, Thm, Thm]:
        assert not wit_th.hyps
        assert isinstance(wit_th.concl, App)
        pred = wit_th.concl.f
        assert isinstance(pred.ty, TyOp) and pred.ty.name == "->"
        r_ty = pred.ty.args[0]
        self._emit(ot_quote(name), ot_quote(abs_name), ot_quote(rep_name))
        self._push_list([lambda v=v: self._emit(ot_quote(v)) for v in tyvars])
        self._push_ref(wit_th.ref_id)
        self._emit("defineTypeOp")
        # stack bottom-to-top: tyop, absConst, repConst, absRepThm, repAbsThm
        rep_abs_id = self._store_top()
        abs_rep_id = self._store_top()
        rep_c_id = self._store_top()
        abs_c_id = self._store_top()
        tyop_id = self._store_top()
        tprov = f"tdef:{name}"
        aprov = f"abs:{name}"
        rprov = f"rep:{name}"
        self.tyop_ids[(name, tprov)] = tyop_id
        self.const_ids[(abs_name, aprov)] = abs_c_id
        self.const_ids[(rep_name, rprov)] = rep_c_id
        a_ty = TyOp(name, tuple(TyVar(v) for v in tyvars), tprov)
        abs_c = Const(abs_name, arr(r_ty, a_ty), aprov)
        rep_c = Const(rep_name, arr(a_ty, r_ty), rprov)
        va = Var("a", a_ty)
        vr = Var("r", r_ty)
        abs_rep = Thm((), self.eq(lam(va, app(abs_c, app(rep_c, va))), lam(va, va)), abs_rep_id)
        rep_abs = Thm((), self.eq(lam(vr, self.eq(app(rep_c, app(abs_c, vr)), vr)), lam(vr, app(pred, vr))), rep_abs_id)
        return tprov, abs_c, rep_c, abs_rep, rep_abs

    def export_thm(self, th: Thm, hyps: Sequence[Tm] | None = None, concl: Tm | None = None) -> None:
        hs = th.hyps if hyps is None else hyps
        c = th.concl if concl is None else concl
        assert alpha_eq(c, th.concl), f"export_thm concl mismatch:\n  want: {c}\n  got:  {th.concl}"
        hids = [self._tm_ref(h) for h in hs]
        cid = self._tm_ref(c)
        self._push_ref(th.ref_id)
        self._push_list([lambda hid=hid: self._push_ref(hid) for hid in hids])
        self._push_ref(cid)
        self._emit("thm")
        self.exports_count += 1

    def render(self) -> str:
        return "\n".join(self.lines) + "\n"


# ---------------------------------------------------------------------------
# HOL4 `bool` derived inference rules (strictly from the 13 BoolDefs axioms!)
# ---------------------------------------------------------------------------

class HOLBool:
    def __init__(self, b: OTBuilder) -> None:
        self.b = b
        self.T = Const("HOL4.bool.T", BOOL)
        self.F = Const("HOL4.bool.F", BOOL)
        self.NOT = Const("HOL4.bool.~", arr(BOOL, BOOL))
        self.AND = Const("HOL4.bool./\\", arr(BOOL, arr(BOOL, BOOL)))
        self.OR = Const("HOL4.bool.\\/", arr(BOOL, arr(BOOL, BOOL)))
        self.IMP = Const("HOL4.min.==>", arr(BOOL, arr(BOOL, BOOL)))

        # Load ONLY the 13 exact BoolDefs.axioms (ax0 .. ax12)!
        p = Var("p", BOOL)
        q = Var("q", BOOL)
        r = Var("r", BOOL)
        t = Var("t", BOOL)
        f2 = Var("f", arr(BOOL, arr(BOOL, BOOL)))
        P_A = Var("P", arr(TV_A, BOOL))
        x_A = Var("x", TV_A)
        y_A = Var("y", TV_A)
        f_AB = Var("f", arr(TV_A, TV_B))
        g_AB = Var("g", arr(TV_A, TV_B))

        # ax0: T
        self.TRUTH = b.axiom([], self.T)
        # ax1: (==>) = \p q. (p /\ q) = p
        self.IMP_DEF = b.axiom([], b.eq(self.IMP, lams([p, q], b.eq(self.mk_and(p, q), p))))
        # ax2: (!) = \P. P = \x. T
        self.FORALL_DEF = b.axiom([], b.eq(self.c_forall(TV_A), lam(P_A, b.eq(P_A, lam(x_A, self.T)))))
        # ax3: (/\) = \p q. (\f. f p q) = (\f. f T T)
        self.AND_DEF = b.axiom(
            [],
            b.eq(self.AND, lams([p, q], b.eq(lam(f2, apps(f2, p, q)), lam(f2, apps(f2, self.T, self.T))))),
        )
        # ax4: !f g. (f = g) = (!x. f x = g x)
        self.FUN_EQ_THM = b.axiom(
            [],
            self.mk_foralls([f_AB, g_AB], b.eq(b.eq(f_AB, g_AB), self.mk_forall(x_A, b.eq(app(f_AB, x_A), app(g_AB, x_A))))),
        )
        # ax5: (?) = \P. !q. (!x. P x ==> q) ==> q
        self.EXISTS_DEF = b.axiom(
            [],
            b.eq(
                self.c_exists(TV_A),
                lam(P_A, self.mk_forall(q, self.mk_imp(self.mk_forall(x_A, self.mk_imp(app(P_A, x_A), q)), q))),
            ),
        )
        # ax6: !t. (F = t) = ~t
        self.F_EQ_NOT = b.axiom([], self.mk_forall(t, b.eq(b.eq(self.F, t), self.mk_not(t))))
        # ax7: !P. ~(?x. P x) = (!x. ~P x)
        self.NOT_EXISTS_THM = b.axiom(
            [],
            self.mk_forall(P_A, b.eq(self.mk_not(self.mk_exists(x_A, app(P_A, x_A))), self.mk_forall(x_A, self.mk_not(app(P_A, x_A))))),
        )
        # ax8: !x y. (x = y) = (y = x)
        self.EQ_SYM_EQ = b.axiom([], self.mk_foralls([x_A, y_A], b.eq(b.eq(x_A, y_A), b.eq(y_A, x_A))))
        # ax9: !t. (T = t) = t
        self.EQ_T_LEFT = b.axiom([], self.mk_forall(t, b.eq(b.eq(self.T, t), t)))
        # ax10: !P x. P x ==> P (@ P)
        self.SELECT_AX = b.axiom(
            [],
            self.mk_foralls([P_A, x_A], self.mk_imp(app(P_A, x_A), app(P_A, app(self.c_sel(TV_A), P_A)))),
        )
        # ax11: !t. (t = T) \/ (t = F)
        self.BOOL_CASES_AX = b.axiom([], self.mk_forall(t, self.mk_or(b.eq(t, self.T), b.eq(t, self.F))))
        # ax12: (\/) = \p q. !r. (p ==> r) ==> (q ==> r) ==> r
        self.OR_DEF = b.axiom(
            [],
            b.eq(self.OR, lams([p, q], self.mk_forall(r, self.mk_imp(self.mk_imp(p, r), self.mk_imp(self.mk_imp(q, r), r))))),
        )

        # Bootstrap derived facts immediately
        self.FALSITY_THM = self._prove_falsity()
        self._init_ground_bool_rules()

    # -- Term constructors --

    def c_forall(self, a: Ty) -> Const:
        return Const("HOL4.bool.!", arr(arr(a, BOOL), BOOL))

    def c_exists(self, a: Ty) -> Const:
        return Const("HOL4.bool.?", arr(arr(a, BOOL), BOOL))

    def c_sel(self, a: Ty) -> Const:
        return Const("HOL4.min.@", arr(arr(a, BOOL), a))

    def mk_not(self, p: Tm) -> Tm:
        return app(self.NOT, p)

    def mk_and(self, p: Tm, q: Tm) -> Tm:
        return apps(self.AND, p, q)

    def mk_or(self, p: Tm, q: Tm) -> Tm:
        return apps(self.OR, p, q)

    def mk_imp(self, p: Tm, q: Tm) -> Tm:
        return apps(self.IMP, p, q)

    def mk_forall(self, v: Var, body: Tm) -> Tm:
        return app(self.c_forall(v.ty), lam(v, body))

    def mk_foralls(self, vs: Sequence[Var], body: Tm) -> Tm:
        cur = body
        for v in reversed(vs):
            cur = self.mk_forall(v, cur)
        return cur

    def mk_exists(self, v: Var, body: Tm) -> Tm:
        return app(self.c_exists(v.ty), lam(v, body))

    def mk_sel(self, v: Var, body: Tm) -> Tm:
        return app(self.c_sel(v.ty), lam(v, body))

    # -- Equality & congruence helpers --

    def ap_term(self, f: Tm, eq_th: Thm) -> Thm:
        return self.b.app_thm(self.b.refl(f), eq_th)

    def ap_thm(self, f_eq: Thm, a: Tm) -> Thm:
        return self.b.app_thm(f_eq, self.b.refl(a))

    def eqt_intro(self, th: Thm) -> Thm:
        return self.b.deduct_antisym(th, self.TRUTH)

    def eqt_elim(self, th: Thm) -> Thm:
        return self.b.eq_mp(self.b.sym(th), self.TRUTH)

    def beta_rule(self, th: Thm) -> Thm:
        return self.b.eq_mp(self.b.beta_conv(th.concl), th)

    def eta_conv(self, t: Tm) -> Thm:
        r"""Prove |- (\x. f x) = f using FUN_EQ_THM."""
        assert isinstance(t, Abs) and isinstance(t.body, App) and t.body.a == t.v and t.v not in free_vars(t.body.f)
        f = t.body.f
        x = t.v
        ft = f.ty
        assert isinstance(ft, TyOp) and ft.name == "->"
        a_ty, b_ty = ft.args
        # |- !x. (\x. f x) x = f x
        beta_x = self.b.beta_conv(app(t, x))
        gen_th = self.gen(x, beta_x)
        fe = self.specs([t, f], self.b.subst(self.FUN_EQ_THM, {"A": a_ty, "B": b_ty}))
        return self.b.eq_mp(self.b.sym(fe), gen_th)

    # -- Quantifier rules --

    def gen(self, v: Var, th: Thm) -> Thm:
        # th: Γ |- p  -->  Γ |- !v. p
        p_eq_T = self.eqt_intro(th)
        abs_eq = self.b.abs_thm(v, p_eq_T)  # |- (\v. p) = (\v. T)
        fd = self.b.subst(self.FORALL_DEF, {"A": v.ty})
        lhs = self.ap_thm(fd, lam(v, th.concl))
        rhs = self.b.beta_conv(self.b.dest_eq(lhs.concl)[1])
        eq1 = self.b.trans(lhs, rhs)  # |- (!v. p) = ((\v. p) = (\v. T))
        return self.b.eq_mp(self.b.sym(eq1), abs_eq)

    def gens(self, vs: Sequence[Var], th: Thm) -> Thm:
        cur = th
        for v in reversed(vs):
            cur = self.gen(v, cur)
        return cur

    def spec(self, tm: Tm, th: Thm) -> Thm:
        # th: Γ |- !P  (where P = \v. body OR arbitrary P : a -> bool)
        assert isinstance(th.concl, App) and isinstance(th.concl.f, Const) and th.concl.f.name == "HOL4.bool.!"
        pred = th.concl.a
        a_ty = tm.ty
        fd = self.b.subst(self.FORALL_DEF, {"A": a_ty})
        lhs = self.ap_thm(fd, pred)
        rhs = self.b.beta_conv(self.b.dest_eq(lhs.concl)[1])
        eq1 = self.b.trans(lhs, rhs)  # |- (! pred) = (pred = \x. T)
        pred_eq = self.b.eq_mp(eq1, th)  # |- pred = \x. T
        at_tm = self.ap_thm(pred_eq, tm)  # |- pred tm = (\x. T) tm
        rhs_beta = self.b.beta_conv(self.b.dest_eq(at_tm.concl)[1])  # |- (\x. T) tm = T
        pred_tm_T = self.b.trans(at_tm, rhs_beta)  # |- pred tm = T
        res = self.eqt_elim(pred_tm_T)
        if isinstance(pred, Abs):
            res = self.b.eq_mp(self.b.beta_conv(res.concl), res)
        return res

    def specs(self, tms: Sequence[Tm], th: Thm) -> Thm:
        cur = th
        for t in tms:
            cur = self.spec(t, cur)
        return cur

    # -- Conjunction rules --

    def _and_expand(self, p: Tm, q: Tm) -> Thm:
        # |- (p /\ q) = ((\f. f p q) = (\f. f T T))
        e1 = self.ap_thm(self.AND_DEF, p)
        e2 = self.b.trans(e1, self.b.beta_conv(self.b.dest_eq(e1.concl)[1]))
        e3 = self.ap_thm(e2, q)
        return self.b.trans(e3, self.b.beta_conv(self.b.dest_eq(e3.concl)[1]))

    def conj(self, th1: Thm, th2: Thm) -> Thm:
        p, q = th1.concl, th2.concl
        e1 = self.eqt_intro(th1)
        e2 = self.eqt_intro(th2)
        f = Var("f", arr(BOOL, arr(BOOL, BOOL)))
        eq_f = self.b.app_thm(self.ap_term(f, e1), e2)  # |- f p q = f T T
        abs_eq = self.b.abs_thm(f, eq_f)
        return self.b.eq_mp(self.b.sym(self._and_expand(p, q)), abs_eq)

    def conjunct1(self, th: Thm) -> Thm:
        assert isinstance(th.concl, App) and isinstance(th.concl.f, App)
        p, q = th.concl.f.a, th.concl.a
        eq_fn = self.b.eq_mp(self._and_expand(p, q), th)
        x = Var("x", BOOL)
        y = Var("y", BOOL)
        proj1 = lams([x, y], x)
        e1 = self.ap_thm(eq_fn, proj1)
        # LHS: (\f. f p q) proj1 -> proj1 p q -> p
        l0, r0 = self.b.dest_eq(e1.concl)
        lb1 = self.b.beta_conv(l0)
        l1 = self.b.dest_eq(lb1.concl)[1]
        lb2 = self.ap_thm(self.b.beta_conv(l1.f), q)
        lb3 = self.b.beta_conv(self.b.dest_eq(lb2.concl)[1])
        l_red = self.b.trans(self.b.trans(lb1, lb2), lb3)  # |- l0 = p
        rb1 = self.b.beta_conv(r0)
        r1 = self.b.dest_eq(rb1.concl)[1]
        rb2 = self.ap_thm(self.b.beta_conv(r1.f), self.T)
        rb3 = self.b.beta_conv(self.b.dest_eq(rb2.concl)[1])
        r_red = self.b.trans(self.b.trans(rb1, rb2), rb3)  # |- r0 = T
        p_eq_T = self.b.trans(self.b.trans(self.b.sym(l_red), e1), r_red)
        return self.eqt_elim(p_eq_T)

    def conjunct2(self, th: Thm) -> Thm:
        assert isinstance(th.concl, App) and isinstance(th.concl.f, App)
        p, q = th.concl.f.a, th.concl.a
        eq_fn = self.b.eq_mp(self._and_expand(p, q), th)
        x = Var("x", BOOL)
        y = Var("y", BOOL)
        proj2 = lams([x, y], y)
        e1 = self.ap_thm(eq_fn, proj2)
        l0, r0 = self.b.dest_eq(e1.concl)
        lb1 = self.b.beta_conv(l0)
        l1 = self.b.dest_eq(lb1.concl)[1]
        lb2 = self.ap_thm(self.b.beta_conv(l1.f), q)
        lb3 = self.b.beta_conv(self.b.dest_eq(lb2.concl)[1])
        l_red = self.b.trans(self.b.trans(lb1, lb2), lb3)
        rb1 = self.b.beta_conv(r0)
        r1 = self.b.dest_eq(rb1.concl)[1]
        rb2 = self.ap_thm(self.b.beta_conv(r1.f), self.T)
        rb3 = self.b.beta_conv(self.b.dest_eq(rb2.concl)[1])
        r_red = self.b.trans(self.b.trans(rb1, rb2), rb3)
        q_eq_T = self.b.trans(self.b.trans(self.b.sym(l_red), e1), r_red)
        return self.eqt_elim(q_eq_T)

    # -- Implication rules --

    def _imp_expand(self, p: Tm, q: Tm) -> Thm:
        # |- (p ==> q) = ((p /\ q) = p)
        e1 = self.ap_thm(self.IMP_DEF, p)
        e2 = self.b.trans(e1, self.b.beta_conv(self.b.dest_eq(e1.concl)[1]))
        e3 = self.ap_thm(e2, q)
        return self.b.trans(e3, self.b.beta_conv(self.b.dest_eq(e3.concl)[1]))

    def mp(self, imp_th: Thm, p_th: Thm) -> Thm:
        assert isinstance(imp_th.concl, App) and isinstance(imp_th.concl.f, App)
        p, q = imp_th.concl.f.a, imp_th.concl.a
        assert alpha_eq(p, p_th.concl)
        eq_pq_p = self.b.eq_mp(self._imp_expand(p, q), imp_th)
        pq = self.b.eq_mp(self.b.sym(eq_pq_p), p_th)
        return self.conjunct2(pq)

    def disch(self, p: Tm, th: Thm) -> Thm:
        # Γ |- q  -->  Γ \ {p} |- p ==> q
        q = th.concl
        hp = self.b.assume(p)
        th1 = self.conj(hp, th)              # Γ ∪ {p} |- p /\ q
        th2 = self.conjunct1(self.b.assume(self.mk_and(p, q)))  # p /\ q |- p
        eq_pq_p = self.b.deduct_antisym(th1, th2)  # Γ \ {p} |- (p /\ q) = p
        return self.b.eq_mp(self.b.sym(self._imp_expand(p, q)), eq_pq_p)

    def undisch(self, th: Thm) -> Thm:
        assert isinstance(th.concl, App) and isinstance(th.concl.f, App)
        p = th.concl.f.a
        return self.mp(th, self.b.assume(p))

    def imp_antisym(self, th1: Thm, th2: Thm) -> Thm:
        return self.b.deduct_antisym(self.undisch(th2), self.undisch(th1))

    # -- Existential rules --

    def _exists_expand(self, pred: Tm) -> Thm:
        a_ty = pred.ty.args[0]  # type: ignore[union-attr]
        e1 = self.ap_thm(self.b.subst(self.EXISTS_DEF, {"A": a_ty}), pred)
        return self.b.trans(e1, self.b.beta_conv(self.b.dest_eq(e1.concl)[1]))

    def exists_intro(self, pred: Tm, wit: Tm, th: Thm) -> Thm:
        # th: Γ |- pred wit (or beta-reduced body[wit/v] if pred = \v. body)
        if isinstance(pred, Abs):
            p_wit = self.b.eq_mp(self.b.sym(self.b.beta_conv(app(pred, wit))), th)
        else:
            p_wit = th
        a_ty = wit.ty
        hyp_fvs: set[Var] = set()
        for hh in p_wit.hyps:
            hyp_fvs.update(free_vars(hh))
        q = fresh_var("q", BOOL, free_vars(pred) | free_vars(wit) | hyp_fvs)
        x = fresh_var("x", a_ty, free_vars(pred) | hyp_fvs | {q})
        h = self.b.assume(self.mk_forall(x, self.mk_imp(app(pred, x), q)))
        hq = self.mp(self.spec(wit, h), p_wit)
        body = self.gen(q, self.disch(h.concl, hq))
        return self.b.eq_mp(self.b.sym(self._exists_expand(pred)), body)

    def choose(self, v: Var, ex_th: Thm, body_th: Thm) -> Thm:
        # ex_th: Γ1 |- ?P, body_th: Γ2, P v |- C (v not free in C or Γ2\{P v})
        assert isinstance(ex_th.concl, App) and isinstance(ex_th.concl.f, Const) and ex_th.concl.f.name == "HOL4.bool.?"
        pred = ex_th.concl.a
        c = body_th.concl
        if isinstance(pred, Abs):
            pv = self.b.eq_mp(self.b.beta_conv(app(pred, v)), self.b.assume(app(pred, v)))
            b2 = self.b.prove_hyp(pv, body_th)
            hyp_tm = app(pred, v)
        else:
            b2 = body_th
            hyp_tm = app(pred, v)
        imp_v = self.gen(v, self.disch(hyp_tm, b2))  # |- !v. pred v ==> C
        exp = self.b.eq_mp(self._exists_expand(pred), ex_th)
        return self.mp(self.spec(c, exp), imp_v)

    # -- FALSITY, negation & disjunction rules --

    def _prove_falsity(self) -> Thm:
        # Prove |- !p. F ==> p strictly from ax0..ax12!
        hF = self.b.assume(self.F)
        F_eq_T = self.eqt_intro(hF)  # F |- F = T
        t = Var("t", BOOL)
        # F |- !t. t = ~t
        f_eq_not = self.spec(t, self.F_EQ_NOT)  # |- (F = t) = ~t
        lhs_eq = self.ap_thm(self.ap_term(Const("=", arr(BOOL, arr(BOOL, BOOL))), F_eq_T), t)  # F |- (F = t) = (T = t)
        T_eq_t_eq_nott = self.b.trans(self.b.sym(lhs_eq), f_eq_not)  # F |- (T = t) = ~t
        t_eq_nott = self.b.trans(self.b.sym(self.spec(t, self.EQ_T_LEFT)), T_eq_t_eq_nott)  # F |- t = ~t
        # ?x:bool. x holds (witness T)
        x = Var("x", BOOL)
        ex_x = self.exists_intro(lam(x, x), self.T, self.TRUTH)  # |- ?x. x
        # From t = ~t at t = (?x. x), we get F |- ~(?x. x)
        not_ex_x = self.b.eq_mp(self.b.subst(t_eq_nott, {}, {t: ex_x.concl}), ex_x)
        # By ax7 (NOT_EXISTS_THM), F |- !x. ~x
        ne = self.spec(lam(x, x), self.b.subst(self.NOT_EXISTS_THM, {"A": BOOL}))
        # Note ax7 has ~(?x. P x) = !x. ~P x; reduce (\x. x) x -> x inside
        bx = self.b.beta_conv(app(lam(x, x), x))
        lhs_rw = self.ap_term(self.NOT, self.ap_term(self.c_exists(BOOL), self.b.abs_thm(x, bx)))
        rhs_rw = self.ap_term(self.c_forall(BOOL), self.b.abs_thm(x, self.ap_term(self.NOT, bx)))
        ne_simp = self.b.trans(self.b.trans(self.b.sym(lhs_rw), ne), rhs_rw)  # |- ~(?x. x) = !x. ~x
        all_not = self.b.eq_mp(ne_simp, not_ex_x)  # F |- !x. ~x
        p = Var("p", BOOL)
        not_p = self.spec(p, all_not)  # F |- ~p
        p_holds = self.b.eq_mp(self.b.sym(self.b.subst(t_eq_nott, {}, {t: p})), not_p)  # F |- p
        return self.gen(p, self.disch(self.F, p_holds))

    def contr(self, tm: Tm, th_F: Thm) -> Thm:
        return self.mp(self.spec(tm, self.FALSITY_THM), th_F)

    def not_elim(self, th: Thm) -> Thm:
        # Γ |- ~p  -->  Γ |- p ==> F
        assert isinstance(th.concl, App) and th.concl.f == self.NOT
        p = th.concl.a
        F_eq_p = self.b.eq_mp(self.b.sym(self.spec(p, self.F_EQ_NOT)), th)  # |- F = p
        hp = self.b.assume(p)
        hF = self.b.eq_mp(self.b.sym(F_eq_p), hp)  # p |- F
        return self.disch(p, hF)

    def not_intro(self, th: Thm) -> Thm:
        # Γ |- p ==> F  -->  Γ |- ~p
        assert isinstance(th.concl, App) and isinstance(th.concl.f, App)
        p = th.concl.f.a
        p_to_F = self.undisch(th)  # p |- F
        F_to_p = self.contr(p, self.b.assume(self.F))  # F |- p
        F_eq_p = self.b.deduct_antisym(p_to_F, F_to_p)  # |- F = p
        return self.b.eq_mp(self.spec(p, self.F_EQ_NOT), F_eq_p)

    def eqf_intro(self, th_not: Thm) -> Thm:
        # Γ |- ~p --> Γ |- p = F
        assert isinstance(th_not.concl, App) and th_not.concl.f == self.NOT
        p = th_not.concl.a
        return self.b.sym(self.b.eq_mp(self.b.sym(self.spec(p, self.F_EQ_NOT)), th_not))

    def eqf_elim(self, th_eqF: Thm) -> Thm:
        # Γ |- p = F --> Γ |- ~p
        p, _ = self.b.dest_eq(th_eqF.concl)
        return self.b.eq_mp(self.spec(p, self.F_EQ_NOT), self.b.sym(th_eqF))

    def _or_expand(self, p: Tm, q: Tm) -> Thm:
        e1 = self.ap_thm(self.OR_DEF, p)
        e2 = self.b.trans(e1, self.b.beta_conv(self.b.dest_eq(e1.concl)[1]))
        e3 = self.ap_thm(e2, q)
        return self.b.trans(e3, self.b.beta_conv(self.b.dest_eq(e3.concl)[1]))

    def disj1(self, th: Thm, q: Tm) -> Thm:
        p = th.concl
        hyp_fvs: set[Var] = set()
        for hh in th.hyps:
            hyp_fvs.update(free_vars(hh))
        r = fresh_var("r", BOOL, free_vars(p) | free_vars(q) | hyp_fvs)
        h1 = self.b.assume(self.mk_imp(p, r))
        h2 = self.b.assume(self.mk_imp(q, r))
        hr = self.mp(h1, th)
        body = self.gen(r, self.disch(h1.concl, self.disch(h2.concl, hr)))
        return self.b.eq_mp(self.b.sym(self._or_expand(p, q)), body)

    def disj2(self, p: Tm, th: Thm) -> Thm:
        q = th.concl
        hyp_fvs: set[Var] = set()
        for hh in th.hyps:
            hyp_fvs.update(free_vars(hh))
        r = fresh_var("r", BOOL, free_vars(p) | free_vars(q) | hyp_fvs)
        h1 = self.b.assume(self.mk_imp(p, r))
        h2 = self.b.assume(self.mk_imp(q, r))
        hr = self.mp(h2, th)
        body = self.gen(r, self.disch(h1.concl, self.disch(h2.concl, hr)))
        return self.b.eq_mp(self.b.sym(self._or_expand(p, q)), body)

    def disj_cases(self, disj_th: Thm, th1: Thm, th2: Thm) -> Thm:
        assert isinstance(disj_th.concl, App) and isinstance(disj_th.concl.f, App)
        p, q = disj_th.concl.f.a, disj_th.concl.a
        assert alpha_eq(th1.concl, th2.concl)
        c = th1.concl
        exp = self.b.eq_mp(self._or_expand(p, q), disj_th)
        step = self.spec(c, exp)
        return self.mp(self.mp(step, self.disch(p, th1)), self.disch(q, th2))

    def bool_cases(self, t: Tm, th_T: Thm, th_F: Thm) -> Thm:
        """Given (t=T |- C) and (t=F |- C), derive |- C."""
        return self.disj_cases(self.spec(t, self.BOOL_CASES_AX), th_T, th_F)

    def ccontr(self, p: Tm, th_F: Thm) -> Thm:
        """Given (~p |- F), derive |- p."""
        # Case p = T -> p; Case p = F -> ~p -> F -> p
        hT = self.b.assume(self.b.eq(p, self.T))
        cT = self.eqt_elim(hT)
        hF = self.b.assume(self.b.eq(p, self.F))
        not_p = self.eqf_elim(hF)
        cF = self.contr(p, self.b.prove_hyp(not_p, th_F))
        return self.bool_cases(p, cT, cF)

    # -- Ground boolean evaluator & automatic truth-table prover --

    def _init_ground_bool_rules(self) -> None:
        # ~T = F and ~F = T
        self.NOT_T = self.eqf_intro(self.not_intro(self.disch(self.mk_not(self.T), self.mp(self.not_elim(self.b.assume(self.mk_not(self.T))), self.TRUTH))))
        # Wait: simpler! From F_EQ_NOT at T: (F = T) = ~T, and F = T ==> F -> ~T = F
        h_not_T = self.b.assume(self.mk_not(self.T))
        self.NOT_T = self.eqf_intro(self.not_intro(self.disch(self.mk_not(self.T), self.mp(self.not_elim(h_not_T), self.TRUTH))))
        self.NOT_F = self.eqt_intro(self.not_intro(self.disch(self.F, self.b.assume(self.F))))
        self.T_EQ_T = self.eqt_intro(self.b.refl(self.T))
        self.F_EQ_F = self.eqt_intro(self.b.refl(self.F))
        h_TF = self.b.assume(self.b.eq(self.T, self.F))
        self.T_EQ_F = self.eqf_intro(self.not_intro(self.disch(h_TF.concl, self.b.eq_mp(h_TF, self.TRUTH))))
        h_FT = self.b.assume(self.b.eq(self.F, self.T))
        self.F_EQ_T = self.eqf_intro(self.not_intro(self.disch(h_FT.concl, self.b.eq_mp(self.b.sym(h_FT), self.TRUTH))))

        # Ground tables for /\, \/, ==>
        self.AND_TT = self.eqt_intro(self.conj(self.TRUTH, self.TRUTH))
        self.AND_TF = self.eqf_intro(self.not_intro(self.disch(self.mk_and(self.T, self.F), self.conjunct2(self.b.assume(self.mk_and(self.T, self.F))))))
        self.AND_FT = self.eqf_intro(self.not_intro(self.disch(self.mk_and(self.F, self.T), self.conjunct1(self.b.assume(self.mk_and(self.F, self.T))))))
        self.AND_FF = self.eqf_intro(self.not_intro(self.disch(self.mk_and(self.F, self.F), self.conjunct1(self.b.assume(self.mk_and(self.F, self.F))))))

        self.OR_TT = self.eqt_intro(self.disj1(self.TRUTH, self.T))
        self.OR_TF = self.eqt_intro(self.disj1(self.TRUTH, self.F))
        self.OR_FT = self.eqt_intro(self.disj2(self.F, self.TRUTH))
        h_FF = self.b.assume(self.mk_or(self.F, self.F))
        self.OR_FF = self.eqf_intro(self.not_intro(self.disch(h_FF.concl, self.disj_cases(h_FF, self.b.assume(self.F), self.b.assume(self.F)))))

        self.IMP_TT = self.eqt_intro(self.disch(self.T, self.TRUTH))
        self.IMP_FT = self.eqt_intro(self.disch(self.F, self.TRUTH))
        self.IMP_FF = self.eqt_intro(self.disch(self.F, self.b.assume(self.F)))
        h_ITF = self.b.assume(self.mk_imp(self.T, self.F))
        self.IMP_TF = self.eqf_intro(self.not_intro(self.disch(h_ITF.concl, self.mp(h_ITF, self.TRUTH))))

        self.COND_CONST: Optional[Const] = None
        self.COND_T_THM: Optional[Thm] = None  # |- !x y. COND T x y = x
        self.COND_F_THM: Optional[Thm] = None  # |- !x y. COND F x y = y

    def eval_bool_tm(self, t: Tm, env: Dict[Tm, Thm]) -> Thm:
        """
        Given `env` mapping boolean atoms (or vars) to `Γ |- atom = T` or `Γ |- atom = F`,
        recursively reduce `t` to `Γ |- t = T` or `Γ |- t = F` (or `Γ |- t = t'` if non-bool).
        """
        if t in env:
            return env[t]
        if t == self.T or t == self.F:
            return self.b.refl(t)
        if isinstance(t, App):
            # ~a
            if t.f == self.NOT:
                ea = self.eval_bool_tm(t.a, env)
                va = self.b.dest_eq(ea.concl)[1]
                e1 = self.ap_term(self.NOT, ea)
                if va == self.T:
                    return self.b.trans(e1, self.NOT_T)
                if va == self.F:
                    return self.b.trans(e1, self.NOT_F)
                return e1
            # Binary ops: /\, \/, ==>, = on bool
            if isinstance(t.f, App):
                op = t.f.f
                a, b_tm = t.f.a, t.a
                if op == self.AND:
                    ea = self.eval_bool_tm(a, env)
                    eb = self.eval_bool_tm(b_tm, env)
                    e1 = self.b.app_thm(self.ap_term(self.AND, ea), eb)
                    va, vb = self.b.dest_eq(ea.concl)[1], self.b.dest_eq(eb.concl)[1]
                    tbl = {(self.T, self.T): self.AND_TT, (self.T, self.F): self.AND_TF,
                           (self.F, self.T): self.AND_FT, (self.F, self.F): self.AND_FF}
                    return self.b.trans(e1, tbl[(va, vb)]) if (va, vb) in tbl else e1
                if op == self.OR:
                    ea = self.eval_bool_tm(a, env)
                    eb = self.eval_bool_tm(b_tm, env)
                    e1 = self.b.app_thm(self.ap_term(self.OR, ea), eb)
                    va, vb = self.b.dest_eq(ea.concl)[1], self.b.dest_eq(eb.concl)[1]
                    tbl = {(self.T, self.T): self.OR_TT, (self.T, self.F): self.OR_TF,
                           (self.F, self.T): self.OR_FT, (self.F, self.F): self.OR_FF}
                    return self.b.trans(e1, tbl[(va, vb)]) if (va, vb) in tbl else e1
                if op == self.IMP:
                    ea = self.eval_bool_tm(a, env)
                    eb = self.eval_bool_tm(b_tm, env)
                    e1 = self.b.app_thm(self.ap_term(self.IMP, ea), eb)
                    va, vb = self.b.dest_eq(ea.concl)[1], self.b.dest_eq(eb.concl)[1]
                    tbl = {(self.T, self.T): self.IMP_TT, (self.T, self.F): self.IMP_TF,
                           (self.F, self.T): self.IMP_FT, (self.F, self.F): self.IMP_FF}
                    return self.b.trans(e1, tbl[(va, vb)]) if (va, vb) in tbl else e1
                if isinstance(op, Const) and op.name == "=" and a.ty == BOOL:
                    ea = self.eval_bool_tm(a, env)
                    eb = self.eval_bool_tm(b_tm, env)
                    e1 = self.b.app_thm(self.ap_term(op, ea), eb)
                    va, vb = self.b.dest_eq(ea.concl)[1], self.b.dest_eq(eb.concl)[1]
                    tbl = {(self.T, self.T): self.T_EQ_T, (self.T, self.F): self.T_EQ_F,
                           (self.F, self.T): self.F_EQ_T, (self.F, self.F): self.F_EQ_F}
                    return self.b.trans(e1, tbl[(va, vb)]) if (va, vb) in tbl else e1
                # COND c x y
                if isinstance(op, App) and isinstance(op.f, Const) and self.COND_CONST is not None and op.f.name == self.COND_CONST.name:
                    cond_tm, x_tm, y_tm = op.a, a, b_tm
                    ec = self.eval_bool_tm(cond_tm, env)
                    vc = self.b.dest_eq(ec.concl)[1]
                    e1 = self.ap_thm(self.ap_thm(self.ap_term(op.f, ec), x_tm), y_tm)
                    if vc == self.T and self.COND_T_THM is not None:
                        ct = self.specs([x_tm, y_tm], self.b.subst(self.COND_T_THM, {"A": x_tm.ty}))
                        e2 = self.b.trans(e1, ct)
                        return self.b.trans(e2, self.eval_bool_tm(x_tm, env)) if x_tm.ty == BOOL else e2
                    if vc == self.F and self.COND_F_THM is not None:
                        cf = self.specs([x_tm, y_tm], self.b.subst(self.COND_F_THM, {"A": y_tm.ty}))
                        e2 = self.b.trans(e1, cf)
                        return self.b.trans(e2, self.eval_bool_tm(y_tm, env)) if y_tm.ty == BOOL else e2
                    return e1
        return self.b.refl(t)

    def prove_taut(self, goal: Tm, atoms: Sequence[Tm]) -> Thm:
        """Automatically prove any boolean tautology by splitting on `atoms`."""
        def go(idx: int, env: Dict[Tm, Thm]) -> Thm:
            if idx == len(atoms):
                ev = self.eval_bool_tm(goal, env)
                assert self.b.dest_eq(ev.concl)[1] == self.T, f"not a tautology at {env}: got {ev.concl}"
                return self.eqt_elim(ev)
            a = atoms[idx]
            hT = self.b.assume(self.b.eq(a, self.T))
            envT = dict(env)
            envT[a] = hT
            thT = go(idx + 1, envT)
            hF = self.b.assume(self.b.eq(a, self.F))
            envF = dict(env)
            envF[a] = hF
            thF = go(idx + 1, envF)
            return self.bool_cases(a, thT, thF)

        return go(0, {})

    def prove_forall_taut(self, vs: Sequence[Var], body: Tm, extra_atoms: Sequence[Tm] = ()) -> Thm:
        atoms = [v for v in vs if v.ty == BOOL] + list(extra_atoms)
        return self.gens(vs, self.prove_taut(body, atoms))

    # -- Convenience: prove equivalence `p = q` by proving p |- q and q |- p --

    def prove_iff(self, p: Tm, q: Tm, fwd: Callable[[Thm], Thm], bwd: Callable[[Thm], Thm]) -> Thm:
        return self.b.deduct_antisym(bwd(self.b.assume(q)), fwd(self.b.assume(p)))


# ---------------------------------------------------------------------------
# Article 1: `min.ot.art` (0 open axioms — primitive `min` theory)
# ---------------------------------------------------------------------------

def build_min_article() -> Tuple[str, int]:
    b = OTBuilder()
    x = Var("x", TV_A)
    b.export_thm(b.refl(x))
    return b.render(), b.exports_count


# ---------------------------------------------------------------------------
# Article 2: `bool.ot.art` (ONLY the 13 BoolDefs axioms; defines all 16
# non-base HOL4.bool.* constants + HOL4.bool.itself; proves all 122 bool/min
# residual theorems used across the 99 Pancake articles!)
# ---------------------------------------------------------------------------

def build_bool_article() -> Tuple[str, int]:
    b = OTBuilder()
    H = HOLBool(b)

    p = Var("p", BOOL)
    q = Var("q", BOOL)
    r = Var("r", BOOL)
    s = Var("s", BOOL)
    t = Var("t", BOOL)
    t1 = Var("t1", TV_A)
    t2 = Var("t2", TV_A)
    v = Var("v", TV_A)
    w_b = Var("w", BOOL)
    x_b = Var("x", BOOL)
    y_b = Var("y", BOOL)
    z_b = Var("z", BOOL)

    xA = Var("x", TV_A)
    yA = Var("y", TV_A)
    zA = Var("z", TV_A)
    wA = Var("w", TV_A)
    xB = Var("x", TV_B)
    yB = Var("y", TV_B)
    PA = Var("P", arr(TV_A, BOOL))
    QA = Var("Q", arr(TV_A, BOOL))
    PB = Var("P", arr(TV_B, BOOL))
    Pbool = Var("P", arr(BOOL, BOOL))
    fAB = Var("f", arr(TV_A, TV_B))
    gAB = Var("g", arr(TV_A, TV_B))
    R_AB = Var("R", arr(TV_A, arr(TV_B, BOOL)))

    # =====================================================================
    # 1. Define ALL 16 non-base HOL4.bool.* constants + HOL4.bool.itself!
    # =====================================================================

    # 1a. IN: \x f. f x
    IN_c, IN_def = b.define_const("HOL4.bool.IN", lams([xA, PA], app(PA, xA)))
    b.export_thm(IN_def)  # [020]

    def mk_in(x: Tm, s_tm: Tm) -> Tm:
        c = Const(IN_c.name, arr(x.ty, arr(arr(x.ty, BOOL), BOOL)), IN_c.prov)
        return apps(c, x, s_tm)

    def in_beta(x: Tm, s_tm: Tm) -> Thm:
        # |- (x IN s) = s x
        d = b.subst(IN_def, {"A": x.ty})
        e1 = H.ap_thm(d, x)
        e2 = b.trans(e1, b.beta_conv(b.dest_eq(e1.concl)[1]))
        e3 = H.ap_thm(e2, s_tm)
        return b.trans(e3, b.beta_conv(b.dest_eq(e3.concl)[1]))

    # 1b. LET: \f x. f x
    LET_c, LET_def = b.define_const("HOL4.bool.LET", lams([fAB, xA], app(fAB, xA)))
    b.export_thm(LET_def)  # [066]

    def mk_let(f: Tm, x: Tm) -> Tm:
        assert isinstance(f.ty, TyOp) and f.ty.name == "->"
        c = Const(LET_c.name, arr(f.ty, arr(f.ty.args[0], f.ty.args[1])), LET_c.prov)
        return apps(c, f, x)

    def let_beta(f: Tm, x: Tm) -> Thm:
        assert isinstance(f.ty, TyOp) and f.ty.name == "->"
        d = b.subst(LET_def, {"A": f.ty.args[0], "B": f.ty.args[1]})
        e1 = H.ap_thm(d, f)
        e2 = b.trans(e1, b.beta_conv(b.dest_eq(e1.concl)[1]))
        e3 = H.ap_thm(e2, x)
        return b.trans(e3, b.beta_conv(b.dest_eq(e3.concl)[1]))

    LET_THM = H.gens([fAB, xA], let_beta(fAB, xA))
    b.export_thm(LET_THM)  # [023]

    # 1c. literal_case: \f x. f x
    LIT_c, LIT_def = b.define_const("HOL4.bool.literal_case", lams([fAB, xA], app(fAB, xA)))
    b.export_thm(LIT_def)  # [070]
    e1 = H.ap_thm(LIT_def, fAB)
    e2 = b.trans(e1, b.beta_conv(b.dest_eq(e1.concl)[1]))
    e3 = H.ap_thm(e2, xA)
    LIT_THM = H.gens([fAB, xA], b.trans(e3, b.beta_conv(b.dest_eq(e3.concl)[1])))
    b.export_thm(LIT_THM)  # [022]

    # 1d. DATATYPE: \x. T
    DT_c, DT_def = b.define_const("HOL4.bool.DATATYPE", lam(xA, H.T))
    b.export_thm(DT_def)
    dt_e1 = H.ap_thm(DT_def, xA)
    b.export_thm(H.gen(xA, b.trans(dt_e1, b.beta_conv(b.dest_eq(dt_e1.concl)[1]))))  # [111]

    # 1e. ARB: @x:A. F
    ARB_c, ARB_def = b.define_const("HOL4.bool.ARB", H.mk_sel(xA, H.F))
    b.export_thm(ARB_def)

    # 1f. ONE_ONE: \f. !x1 x2. (f x1 = f x2) ==> (x1 = x2)
    ONE_ONE_c, ONE_ONE_def = b.define_const(
        "HOL4.bool.ONE_ONE",
        lam(fAB, H.mk_foralls([xA, yA], H.mk_imp(b.eq(app(fAB, xA), app(fAB, yA)), b.eq(xA, yA)))),
    )
    b.export_thm(ONE_ONE_def)
    oo_e1 = H.ap_thm(ONE_ONE_def, fAB)
    b.export_thm(H.gen(fAB, b.trans(oo_e1, b.beta_conv(b.dest_eq(oo_e1.concl)[1]))))  # [075]

    # 1g. ONTO: \f. !y. ?x. y = f x
    ONTO_c, ONTO_def = b.define_const(
        "HOL4.bool.ONTO",
        lam(fAB, H.mk_forall(yB, H.mk_exists(xA, b.eq(yB, app(fAB, xA))))),
    )
    b.export_thm(ONTO_def)
    on_e1 = H.ap_thm(ONTO_def, fAB)
    b.export_thm(H.gen(fAB, b.trans(on_e1, b.beta_conv(b.dest_eq(on_e1.concl)[1]))))  # [013]

    # 1h. TYPE_DEFINITION: \P rep. (!x' x''. rep x' = rep x'' ==> x' = x'') /\ (!x. P x = ?x'. x = rep x')
    rep_BA = Var("rep", arr(TV_B, TV_A))
    TD_c, TD_def = b.define_const(
        "HOL4.bool.TYPE_DEFINITION",
        lams(
            [PA, rep_BA],
            H.mk_and(
                H.mk_foralls([xB, yB], H.mk_imp(b.eq(app(rep_BA, xB), app(rep_BA, yB)), b.eq(xB, yB))),
                H.mk_forall(xA, b.eq(app(PA, xA), H.mk_exists(xB, b.eq(xA, app(rep_BA, xB))))),
            ),
        ),
    )
    b.export_thm(TD_def)  # [083]

    # 1i. ?! (EXISTS_UNIQUE): \P. (? P) /\ (!x y. P x /\ P y ==> x = y)
    EU_c, EU_def = b.define_const(
        "HOL4.bool.?!",
        lam(PA, H.mk_and(app(H.c_exists(TV_A), PA), H.mk_foralls([xA, yA], H.mk_imp(H.mk_and(app(PA, xA), app(PA, yA)), b.eq(xA, yA))))),
    )
    b.export_thm(EU_def)  # [052]

    def mk_eu(v_: Var, body: Tm) -> Tm:
        c = Const(EU_c.name, arr(arr(v_.ty, BOOL), BOOL), EU_c.prov)
        return app(c, lam(v_, body))

    # 1j. COND: \t t1 t2. @x. (t = T ==> x = t1) /\ (t = F ==> x = t2)
    COND_c, COND_def = b.define_const(
        "HOL4.bool.COND",
        lams(
            [t, t1, t2],
            H.mk_sel(xA, H.mk_and(H.mk_imp(b.eq(t, H.T), b.eq(xA, t1)), H.mk_imp(b.eq(t, H.F), b.eq(xA, t2)))),
        ),
    )
    b.export_thm(COND_def)
    H.COND_CONST = COND_c

    def mk_cond(c: Tm, a: Tm, d: Tm) -> Tm:
        cc = Const(COND_c.name, arr(BOOL, arr(a.ty, arr(a.ty, a.ty))), COND_c.prov)
        return apps(cc, c, a, d)

    def _cond_expand(c_tm: Tm, a_tm: Tm, d_tm: Tm) -> Thm:
        cd = b.subst(COND_def, {"A": a_tm.ty})
        e1 = H.ap_thm(cd, c_tm)
        e2 = b.trans(e1, b.beta_conv(b.dest_eq(e1.concl)[1]))
        e3 = H.ap_thm(e2, a_tm)
        e4 = b.trans(e3, b.beta_conv(b.dest_eq(e3.concl)[1]))
        e5 = H.ap_thm(e4, d_tm)
        return b.trans(e5, b.beta_conv(b.dest_eq(e5.concl)[1]))

    # Prove COND T t1 t2 = t1 and COND F t1 t2 = t2!
    def _prove_cond_tf() -> Tuple[Thm, Thm]:
        # Case T: pred = \x. (T = T ==> x = t1) /\ (T = F ==> x = t2)
        eT = _cond_expand(H.T, t1, t2)
        selT = b.dest_eq(eT.concl)[1]
        assert isinstance(selT, App)
        predT = selT.a
        # predT t1 holds!
        pt1_1 = H.disch(b.eq(H.T, H.T), b.refl(t1))
        pt1_2 = H.disch(b.eq(H.T, H.F), H.contr(b.eq(t1, t2), b.eq_mp(b.assume(b.eq(H.T, H.F)), H.TRUTH)))
        pt1 = b.eq_mp(b.sym(b.beta_conv(app(predT, t1))), H.conj(pt1_1, pt1_2))
        sel_sat = H.mp(H.specs([predT, t1], H.SELECT_AX), pt1)
        sel_sat_b = b.eq_mp(b.beta_conv(sel_sat.concl), sel_sat)
        sel_eq_t1 = H.mp(H.conjunct1(sel_sat_b), b.refl(H.T))
        cond_T = H.gens([t1, t2], b.trans(eT, sel_eq_t1))

        # Case F: pred = \x. (F = T ==> x = t1) /\ (F = F ==> x = t2)
        eF = _cond_expand(H.F, t1, t2)
        selF = b.dest_eq(eF.concl)[1]
        assert isinstance(selF, App)
        predF = selF.a
        pt2_1 = H.disch(b.eq(H.F, H.T), H.contr(b.eq(t2, t1), b.eq_mp(b.sym(b.assume(b.eq(H.F, H.T))), H.TRUTH)))
        pt2_2 = H.disch(b.eq(H.F, H.F), b.refl(t2))
        pt2 = b.eq_mp(b.sym(b.beta_conv(app(predF, t2))), H.conj(pt2_1, pt2_2))
        selF_sat = H.mp(H.specs([predF, t2], H.SELECT_AX), pt2)
        selF_sat_b = b.eq_mp(b.beta_conv(selF_sat.concl), selF_sat)
        sel_eq_t2 = H.mp(H.conjunct2(selF_sat_b), b.refl(H.F))
        cond_F = H.gens([t1, t2], b.trans(eF, sel_eq_t2))
        return cond_T, cond_F

    COND_T, COND_F = _prove_cond_tf()
    H.COND_T_THM = COND_T
    H.COND_F_THM = COND_F
    # Export COND_CLAUSES in BOTH quantifier orderings ([019] and [085])!
    b.export_thm(H.gens([t1, t2], H.conj(H.specs([t1, t2], COND_T), H.specs([t1, t2], COND_F))))  # [019]
    b.export_thm(H.conj(COND_T, COND_F))  # [085]

    # 1k. RES_FORALL, RES_EXISTS, RES_EXISTS_UNIQUE, RES_SELECT, RES_ABSTRACT
    RF_c, RF_def = b.define_const(
        "HOL4.bool.RES_FORALL",
        lams([PA, QA], H.mk_forall(xA, H.mk_imp(mk_in(xA, PA), app(QA, xA)))),
    )
    b.export_thm(RF_def)

    def mk_rf(P_: Tm, Q_: Tm) -> Tm:
        a_ty = P_.ty.args[0]  # type: ignore[union-attr]
        c = Const(RF_c.name, arr(arr(a_ty, BOOL), arr(arr(a_ty, BOOL), BOOL)), RF_c.prov)
        return apps(c, P_, Q_)

    def rf_beta(P_: Tm, Q_: Tm) -> Thm:
        a_ty = P_.ty.args[0]  # type: ignore[union-attr]
        e1 = H.ap_thm(b.subst(RF_def, {"A": a_ty}), P_)
        e2 = b.trans(e1, b.beta_conv(b.dest_eq(e1.concl)[1]))
        e3 = H.ap_thm(e2, Q_)
        return b.trans(e3, b.beta_conv(b.dest_eq(e3.concl)[1]))

    b.export_thm(H.gens([PA, QA], rf_beta(PA, QA)))  # [064]

    RE_c, RE_def = b.define_const(
        "HOL4.bool.RES_EXISTS",
        lams([PA, QA], H.mk_exists(xA, H.mk_and(mk_in(xA, PA), app(QA, xA)))),
    )
    b.export_thm(RE_def)

    def mk_re(P_: Tm, Q_: Tm) -> Tm:
        a_ty = P_.ty.args[0]  # type: ignore[union-attr]
        c = Const(RE_c.name, arr(arr(a_ty, BOOL), arr(arr(a_ty, BOOL), BOOL)), RE_c.prov)
        return apps(c, P_, Q_)

    def re_beta(P_: Tm, Q_: Tm) -> Thm:
        a_ty = P_.ty.args[0]  # type: ignore[union-attr]
        e1 = H.ap_thm(b.subst(RE_def, {"A": a_ty}), P_)
        e2 = b.trans(e1, b.beta_conv(b.dest_eq(e1.concl)[1]))
        e3 = H.ap_thm(e2, Q_)
        return b.trans(e3, b.beta_conv(b.dest_eq(e3.concl)[1]))

    b.export_thm(H.gens([PA, QA], re_beta(PA, QA)))  # [063]

    REU_c, REU_def = b.define_const(
        "HOL4.bool.RES_EXISTS_UNIQUE",
        lams(
            [PA, QA],
            H.mk_and(
                mk_re(PA, lam(xA, app(QA, xA))),
                mk_rf(PA, lam(xA, mk_rf(PA, lam(yA, H.mk_imp(H.mk_and(app(QA, xA), app(QA, yA)), b.eq(xA, yA)))))),
            ),
        ),
    )
    b.export_thm(REU_def)
    e1 = H.ap_thm(REU_def, PA)
    e2 = b.trans(e1, b.beta_conv(b.dest_eq(e1.concl)[1]))
    e3 = H.ap_thm(e2, QA)
    b.export_thm(H.gens([PA, QA], b.trans(e3, b.beta_conv(b.dest_eq(e3.concl)[1]))))  # [065]

    RS_c, RS_def = b.define_const(
        "HOL4.bool.RES_SELECT",
        lams([PA, QA], H.mk_sel(xA, H.mk_and(mk_in(xA, PA), app(QA, xA)))),
    )
    b.export_thm(RS_def)
    e1 = H.ap_thm(RS_def, PA)
    e2 = b.trans(e1, b.beta_conv(b.dest_eq(e1.concl)[1]))
    e3 = H.ap_thm(e2, QA)
    b.export_thm(H.gens([PA, QA], b.trans(e3, b.beta_conv(b.dest_eq(e3.concl)[1]))))  # [104]

    # RES_ABSTRACT: \p m x. COND (x IN p) (m x) (@y:B. T)
    RA_c, RA_def = b.define_const(
        "HOL4.bool.RES_ABSTRACT",
        lams([PA, fAB, xA], mk_cond(mk_in(xA, PA), app(fAB, xA), H.mk_sel(yB, H.T))),
    )
    b.export_thm(RA_def)

    def ra_beta(P_: Tm, f_: Tm, x_: Tm) -> Thm:
        e1 = H.ap_thm(RA_def, P_)
        e2 = b.trans(e1, b.beta_conv(b.dest_eq(e1.concl)[1]))
        e3 = H.ap_thm(e2, f_)
        e4 = b.trans(e3, b.beta_conv(b.dest_eq(e3.concl)[1]))
        e5 = H.ap_thm(e4, x_)
        return b.trans(e5, b.beta_conv(b.dest_eq(e5.concl)[1]))

    # Prove [067] RES_ABSTRACT_DEF:
    # (!p m x. x IN p ==> RES_ABSTRACT p m x = m x) /\
    # (!p m1 m2. (!x. x IN p ==> m1 x = m2 x) ==> RES_ABSTRACT p m1 = RES_ABSTRACT p m2)
    def _prove_res_abstract_thm() -> Thm:
        # Part 1: x IN p ==> RES_ABSTRACT p m x = m x
        hx = b.assume(mk_in(xA, PA))
        rb = ra_beta(PA, fAB, xA)
        cc = Const(COND_c.name, arr(BOOL, arr(TV_B, arr(TV_B, TV_B))), COND_c.prov)
        step = H.ap_thm(H.ap_thm(H.ap_term(cc, H.eqt_intro(hx)), app(fAB, xA)), H.mk_sel(yB, H.T))
        ct = H.specs([app(fAB, xA), H.mk_sel(yB, H.T)], b.subst(COND_T, {"A": TV_B}))
        part1 = H.gens([PA, fAB, xA], H.disch(hx.concl, b.trans(b.trans(rb, step), ct)))

        # Part 2: (!x. x IN p ==> f x = g x) ==> RES_ABSTRACT p f = RES_ABSTRACT p g
        hall = b.assume(H.mk_forall(xA, H.mk_imp(mk_in(xA, PA), b.eq(app(fAB, xA), app(gAB, xA)))))
        in_x = mk_in(xA, PA)
        # Case in_x = T:
        hT = b.assume(b.eq(in_x, H.T))
        fx_eq_gx = H.mp(H.spec(xA, hall), H.eqt_elim(hT))
        rf_T = b.trans(b.trans(ra_beta(PA, fAB, xA), H.ap_thm(H.ap_thm(H.ap_term(cc, hT), app(fAB, xA)), H.mk_sel(yB, H.T))), H.specs([app(fAB, xA), H.mk_sel(yB, H.T)], b.subst(COND_T, {"A": TV_B})))
        rg_T = b.trans(b.trans(ra_beta(PA, gAB, xA), H.ap_thm(H.ap_thm(H.ap_term(cc, hT), app(gAB, xA)), H.mk_sel(yB, H.T))), H.specs([app(gAB, xA), H.mk_sel(yB, H.T)], b.subst(COND_T, {"A": TV_B})))
        caseT = b.trans(b.trans(rf_T, fx_eq_gx), b.sym(rg_T))
        # Case in_x = F:
        hF = b.assume(b.eq(in_x, H.F))
        rf_F = b.trans(b.trans(ra_beta(PA, fAB, xA), H.ap_thm(H.ap_thm(H.ap_term(cc, hF), app(fAB, xA)), H.mk_sel(yB, H.T))), H.specs([app(fAB, xA), H.mk_sel(yB, H.T)], b.subst(COND_F, {"A": TV_B})))
        rg_F = b.trans(b.trans(ra_beta(PA, gAB, xA), H.ap_thm(H.ap_thm(H.ap_term(cc, hF), app(gAB, xA)), H.mk_sel(yB, H.T))), H.specs([app(gAB, xA), H.mk_sel(yB, H.T)], b.subst(COND_F, {"A": TV_B})))
        caseF = b.trans(rf_F, b.sym(rg_F))
        ptwise = H.gen(xA, H.bool_cases(in_x, caseT, caseF))
        ra_f = apps(RA_c, PA, fAB)
        ra_g = apps(RA_c, PA, gAB)
        fe = H.specs([ra_f, ra_g], H.FUN_EQ_THM)
        part2 = H.gens([PA, fAB, gAB], H.disch(hall.concl, b.eq_mp(b.sym(fe), ptwise)))
        return H.conj(part1, part2)

    b.export_thm(_prove_res_abstract_thm())  # [067]

    # 1l. `HOL4.bool.itself` via genuine `defineTypeOp` + `HOL4.bool.the_value` via `defineConst`!
    def _define_itself() -> None:
        f_pred = Var("f", arr(TV_A, BOOL))
        constT = lam(xA, H.T)
        pred_itself = lam(f_pred, b.eq(f_pred, constT))
        wit_th = b.eq_mp(b.sym(b.beta_conv(app(pred_itself, constT))), b.refl(constT))
        tprov, abs_i, rep_i, abs_rep, rep_abs = b.define_type_op(
            "HOL4.bool.itself", "HOL4.bool.abs_itself", "HOL4.bool.rep_itself", ["A"], wit_th
        )
        itself_ty = TyOp("HOL4.bool.itself", (TV_A,), tprov)
        the_val_c, the_val_def = b.define_const("HOL4.bool.the_value", app(abs_i, constT))
        b.export_thm(the_val_def)

        # Prove !x : A itself. rep_i x = constT
        xi = Var("x", itself_ty)
        yi = Var("y", itself_ty)
        # abs_rep at x: abs_i (rep_i x) = x
        ar_x = b.trans(
            b.trans(b.sym(b.beta_conv(app(b.dest_eq(abs_rep.concl)[0], xi))), H.ap_thm(abs_rep, xi)),
            b.beta_conv(app(b.dest_eq(abs_rep.concl)[1], xi)),
        )
        # rep_abs at (rep_i x): (rep_i (abs_i (rep_i x)) = rep_i x) = (pred_itself (rep_i x))
        ra_rx = b.trans(
            b.trans(b.sym(b.beta_conv(app(b.dest_eq(rep_abs.concl)[0], app(rep_i, xi)))), H.ap_thm(rep_abs, app(rep_i, xi))),
            b.beta_conv(app(b.dest_eq(rep_abs.concl)[1], app(rep_i, xi))),
        )
        # LHS is rep_i (abs_i (rep_i x)) = rep_i x, proved by AP_TERM rep_i ar_x!
        pred_rx = b.eq_mp(ra_rx, H.ap_term(rep_i, ar_x))
        rx_eq_constT = b.eq_mp(b.beta_conv(pred_rx.concl), pred_rx)  # |- rep_i x = constT
        # Thus x = abs_i (rep_i x) = abs_i constT = the_value!
        x_eq_tv = b.trans(b.trans(b.sym(ar_x), H.ap_term(abs_i, rx_eq_constT)), b.sym(the_val_def))
        y_eq_tv = b.subst(x_eq_tv, {}, {xi: yi})
        # [090] !x y : A itself. x = y
        b.export_thm(H.gens([xi, yi], b.trans(x_eq_tv, b.sym(y_eq_tv))))
        # [108] !x:B. ?f:A itself -> B. f the_value = x
        fn_iB = Var("f", arr(itself_ty, TV_B))
        const_xB = lam(xi, xB)
        ex_body = b.beta_conv(app(const_xB, the_val_c))
        b.export_thm(H.gen(xB, H.exists_intro(lam(fn_iB, b.eq(app(fn_iB, the_val_c), xB)), const_xB, ex_body)))
        # [109] !P:A itself -> bool. P the_value ==> !x. P x
        Pi = Var("P", arr(itself_ty, BOOL))
        hp_tv = b.assume(app(Pi, the_val_c))
        p_x = b.eq_mp(H.ap_term(Pi, b.sym(x_eq_tv)), hp_tv)
        b.export_thm(H.gen(Pi, H.disch(hp_tv.concl, H.gen(xi, p_x))))

    _define_itself()

    # =====================================================================
    # 2. Propositional / boolean-algebra theorems (automatic truth-table!)
    # =====================================================================

    # [002] IMP_CLAUSES
    b.export_thm(H.prove_forall_taut(
        [t],
        H.mk_and(b.eq(H.mk_imp(H.T, t), t),
        H.mk_and(b.eq(H.mk_imp(t, H.T), H.T),
        H.mk_and(b.eq(H.mk_imp(H.F, t), H.T),
        H.mk_and(b.eq(H.mk_imp(t, t), H.T),
                 b.eq(H.mk_imp(t, H.F), H.mk_not(t)))))),
    ))
    # [003] AND_CLAUSES
    b.export_thm(H.prove_forall_taut(
        [t],
        H.mk_and(b.eq(H.mk_and(H.T, t), t),
        H.mk_and(b.eq(H.mk_and(t, H.T), t),
        H.mk_and(b.eq(H.mk_and(H.F, t), H.F),
        H.mk_and(b.eq(H.mk_and(t, H.F), H.F),
                 b.eq(H.mk_and(t, t), t))))),
    ))
    # [004] CONJ_ASSOC
    b.export_thm(H.prove_forall_taut([p, q, r], b.eq(H.mk_and(p, H.mk_and(q, r)), H.mk_and(H.mk_and(p, q), r))))
    # [005] CONJ_COMM
    b.export_thm(H.prove_forall_taut([p, q], b.eq(H.mk_and(p, q), H.mk_and(q, p))))
    # [006] DISJ_ASSOC
    b.export_thm(H.prove_forall_taut([p, q, r], b.eq(H.mk_or(p, H.mk_or(q, r)), H.mk_or(H.mk_or(p, q), r))))
    # [007] DISJ_COMM
    b.export_thm(H.prove_forall_taut([p, q], b.eq(H.mk_or(p, q), H.mk_or(q, p))))
    # [010] NOT_DEF: (~) = \t. t ==> F
    not_ext = H.prove_forall_taut([t], b.eq(H.mk_not(t), H.mk_imp(t, H.F)))
    fe_not = H.specs([H.NOT, lam(t, H.mk_imp(t, H.F))], b.subst(H.FUN_EQ_THM, {"A": BOOL, "B": BOOL}))
    not_body_eq = H.gen(t, b.trans(H.spec(t, not_ext), b.sym(b.beta_conv(app(lam(t, H.mk_imp(t, H.F)), t)))))
    b.export_thm(b.eq_mp(b.sym(fe_not), not_body_eq))
    # [011] IMP_ANTISYM_AX
    b.export_thm(H.prove_forall_taut([p, q], H.mk_imp(H.mk_imp(p, q), H.mk_imp(H.mk_imp(q, p), b.eq(p, q)))))
    # [012] FALSITY
    b.export_thm(H.FALSITY_THM)
    # [014] EQ_CLAUSES
    b.export_thm(H.prove_forall_taut(
        [t],
        H.mk_and(b.eq(b.eq(H.T, t), t),
        H.mk_and(b.eq(b.eq(t, H.T), t),
        H.mk_and(b.eq(b.eq(H.F, t), H.mk_not(t)),
                 b.eq(b.eq(t, H.F), H.mk_not(t))))),
    ))
    # [018] OR_CLAUSES
    b.export_thm(H.prove_forall_taut(
        [t],
        H.mk_and(b.eq(H.mk_or(H.T, t), H.T),
        H.mk_and(b.eq(H.mk_or(t, H.T), H.T),
        H.mk_and(b.eq(H.mk_or(H.F, t), t),
        H.mk_and(b.eq(H.mk_or(t, H.F), t),
                 b.eq(H.mk_or(t, t), t))))),
    ))
    # [021] EXCLUDED_MIDDLE
    b.export_thm(H.prove_forall_taut([t], H.mk_or(t, H.mk_not(t))))
    # [024] AND_IMP_INTRO
    b.export_thm(H.prove_forall_taut([p, q, r], b.eq(H.mk_imp(p, H.mk_imp(q, r)), H.mk_imp(H.mk_and(p, q), r))))
    # [025] IMP_CONG
    b.export_thm(H.prove_forall_taut([p, q, r, s], H.mk_imp(H.mk_and(b.eq(p, q), H.mk_imp(q, b.eq(r, s))), b.eq(H.mk_imp(p, r), H.mk_imp(q, s)))))
    # [026] NOT_ELIM_THM: !t. ~t ==> t ==> F
    b.export_thm(H.prove_forall_taut([t], H.mk_imp(H.mk_not(t), H.mk_imp(t, H.F))))
    # [027] NOT_INTRO_THM: !t. (t ==> F) ==> ~t
    b.export_thm(H.prove_forall_taut([t], H.mk_imp(H.mk_imp(t, H.F), H.mk_not(t))))
    # [028] DE_MORGAN_THM
    b.export_thm(H.prove_forall_taut(
        [p, q],
        H.mk_and(
            b.eq(H.mk_not(H.mk_and(p, q)), H.mk_or(H.mk_not(p), H.mk_not(q))),
            b.eq(H.mk_not(H.mk_or(p, q)), H.mk_and(H.mk_not(p), H.mk_not(q))),
        ),
    ))
    # [033] RIGHT_OR_OVER_AND
    b.export_thm(H.prove_forall_taut([p, q, r], b.eq(H.mk_or(p, H.mk_and(q, r)), H.mk_and(H.mk_or(p, q), H.mk_or(p, r)))))
    # [038] EQ_IMP_THM
    b.export_thm(H.prove_forall_taut([p, q], b.eq(b.eq(p, q), H.mk_and(H.mk_imp(p, q), H.mk_imp(q, p)))))
    # [039] MONO_OR (free vars x, y, z, w)
    b.export_thm(H.prove_taut(H.mk_imp(H.mk_and(H.mk_imp(x_b, y_b), H.mk_imp(z_b, w_b)), H.mk_imp(H.mk_or(x_b, z_b), H.mk_or(y_b, w_b))), [x_b, y_b, z_b, w_b]))
    # [041] MONO_AND (free vars x, y, z, w)
    b.export_thm(H.prove_taut(H.mk_imp(H.mk_and(H.mk_imp(x_b, y_b), H.mk_imp(z_b, w_b)), H.mk_imp(H.mk_and(x_b, z_b), H.mk_and(y_b, w_b))), [x_b, y_b, z_b, w_b]))
    # [045] LEFT_OR_OVER_AND
    b.export_thm(H.prove_forall_taut([p, q, r], b.eq(H.mk_or(H.mk_and(q, r), p), H.mk_and(H.mk_or(q, p), H.mk_or(r, p)))))
    # [056] NOT_IMP
    b.export_thm(H.prove_forall_taut([p, q], b.eq(H.mk_not(H.mk_imp(p, q)), H.mk_and(p, H.mk_not(q)))))
    # [057] IMP_DISJ_THM
    b.export_thm(H.prove_forall_taut([p, q], b.eq(H.mk_imp(p, q), H.mk_or(H.mk_not(p), q))))
    # [062] EQ_IMPLIES
    b.export_thm(H.prove_forall_taut([p, q], H.mk_imp(b.eq(p, q), H.mk_imp(p, q))))
    # [073] COND_EXPAND
    b.export_thm(H.prove_forall_taut([p, q, r], b.eq(mk_cond(p, q, r), H.mk_and(H.mk_or(H.mk_not(p), q), H.mk_or(p, r)))))
    # [076] IMP_CONJ_THM
    b.export_thm(H.prove_forall_taut([p, q, r], b.eq(H.mk_imp(p, H.mk_and(q, r)), H.mk_and(H.mk_imp(p, q), H.mk_imp(p, r)))))
    # [077] DISJ_IMP_THM
    b.export_thm(H.prove_forall_taut([p, q, r], b.eq(H.mk_imp(H.mk_or(p, q), r), H.mk_and(H.mk_imp(p, r), H.mk_imp(q, r)))))
    # [079] RIGHT_AND_OVER_OR
    b.export_thm(H.prove_forall_taut([p, q, r], b.eq(H.mk_and(p, H.mk_or(q, r)), H.mk_or(H.mk_and(p, q), H.mk_and(p, r)))))
    # [080] LEFT_AND_OVER_OR
    b.export_thm(H.prove_forall_taut([p, q, r], b.eq(H.mk_and(H.mk_or(q, r), p), H.mk_or(H.mk_and(q, p), H.mk_and(r, p)))))
    # [081] AND_CONG
    b.export_thm(H.prove_forall_taut([p, q, r, s], H.mk_imp(H.mk_and(H.mk_imp(r, b.eq(p, q)), H.mk_imp(q, b.eq(r, s))), b.eq(H.mk_and(p, r), H.mk_and(q, s)))))
    # [082] OR_ELIM_THM / DISJ_EQ_IMP: !p q. (p = (q \/ p)) = (q ==> p)
    b.export_thm(H.prove_forall_taut([p, q], b.eq(b.eq(p, H.mk_or(q, p)), H.mk_imp(q, p))))
    # [091] OR_IMP_THM: !p q. (p \/ q) = (~p ==> q)
    b.export_thm(H.prove_forall_taut([p, q], b.eq(H.mk_or(p, q), H.mk_imp(H.mk_not(p), q))))
    # [092] IMP_F_EQ_F: !t. (t ==> F) = (t = F)
    b.export_thm(H.prove_forall_taut([t], b.eq(H.mk_imp(t, H.F), b.eq(t, H.F))))
    # [093] EQ_EXPAND
    b.export_thm(H.prove_forall_taut([p, q], b.eq(b.eq(p, q), H.mk_or(H.mk_and(p, q), H.mk_and(H.mk_not(p), H.mk_not(q))))))
    # [112] OR_CONG
    b.export_thm(H.prove_forall_taut([p, q, r, s], H.mk_imp(H.mk_and(H.mk_imp(H.mk_not(r), b.eq(p, q)), H.mk_imp(H.mk_not(q), b.eq(r, s))), b.eq(H.mk_or(p, r), H.mk_or(q, s)))))
    # [113] COND_EXPAND_IMP
    b.export_thm(H.prove_forall_taut([p, q, r], b.eq(mk_cond(p, q, r), H.mk_and(H.mk_imp(p, q), H.mk_imp(H.mk_not(p), r)))))
    # [114] CONTRAPOS_THM (free vars y, x)
    b.export_thm(H.prove_taut(b.eq(H.mk_imp(y_b, x_b), H.mk_imp(H.mk_not(x_b), H.mk_not(y_b))), [x_b, y_b]))
    # [115] DISJ2_THM: !p q. q ==> p \/ q
    b.export_thm(H.prove_forall_taut([p, q], H.mk_imp(q, H.mk_or(p, q))))
    # [116] NOT_IMP_CONG / CONTRAPOS: !p q. (~p ==> ~q) = (q ==> p)
    b.export_thm(H.prove_forall_taut([p, q], b.eq(H.mk_imp(H.mk_not(p), H.mk_not(q)), H.mk_imp(q, p))))
    # [117] CCONTR_THM (free var p): ((~p) ==> F) ==> p
    b.export_thm(H.prove_taut(H.mk_imp(H.mk_imp(H.mk_not(p), H.F), p), [p]))
    # [120] NOT_AND: !p q. ~(p /\ q) = (p ==> ~q)
    b.export_thm(H.prove_forall_taut([p, q], b.eq(H.mk_not(H.mk_and(p, q)), H.mk_imp(p, H.mk_not(q)))))

    # =====================================================================
    # 3. Equality, Beta, Cond, Let, Select, Quantifier & Polymorphic Theorems
    # =====================================================================

    # [000] REFL_CLAUSE: !x. (x = x) = T
    b.export_thm(H.gen(xA, H.eqt_intro(b.refl(xA))))

    # [001] FORALL_SIMP: !p. (!x:A. p) = p
    def _prove_forall_simp() -> Thm:
        lhs = H.mk_forall(xA, p)
        return H.gen(p, H.prove_iff(lhs, p, lambda h: H.spec(xA, h), lambda h: H.gen(xA, h)))

    b.export_thm(_prove_forall_simp())

    # [008] EXISTS_DEF_SELECT: (?) = \P. P (@ P)
    def _prove_exists_sel() -> Thm:
        lhs = H.c_exists(TV_A)
        rhs = lam(PA, app(PA, app(H.c_sel(TV_A), PA)))
        # For each P, (? P) = P (@ P)
        # ->: assume ?P, choose x with P x, apply SELECT_AX -> P (@ P)
        # <-: assume P (@ P), exists_intro with witness (@ P) -> ?P
        p_at_sel = app(PA, app(H.c_sel(TV_A), PA))
        exP = app(H.c_exists(TV_A), PA)
        eqP = H.prove_iff(
            exP,
            p_at_sel,
            lambda h: H.choose(xA, h, H.mp(H.specs([PA, xA], H.SELECT_AX), b.assume(app(PA, xA)))),
            lambda h: H.exists_intro(PA, app(H.c_sel(TV_A), PA), h),
        )
        eqP2 = b.trans(eqP, b.sym(b.beta_conv(app(rhs, PA))))
        fe = H.specs([lhs, rhs], b.subst(H.FUN_EQ_THM, {"A": arr(TV_A, BOOL), "B": BOOL}))
        return b.eq_mp(b.sym(fe), H.gen(PA, eqP2))

    b.export_thm(_prove_exists_sel())

    # [015] SKOLEM_THM: !R. (!x. ?y. R x y) = (?f. !x. R x (f x))
    def _prove_skolem() -> Thm:
        lhs = H.mk_forall(xA, H.mk_exists(yB, apps(R_AB, xA, yB)))
        rhs = H.mk_exists(fAB, H.mk_forall(xA, apps(R_AB, xA, app(fAB, xA))))
        def fwd(h: Thm) -> Thm:
            wit = lam(xA, H.mk_sel(yB, apps(R_AB, xA, yB)))
            ex_y = H.spec(xA, h)
            pred_y = lam(yB, apps(R_AB, xA, yB))
            # choose y with R x y -> SELECT_AX -> R x (@y. R x y)
            hy = b.assume(apps(R_AB, xA, yB))
            hy_p = b.eq_mp(b.sym(b.beta_conv(app(pred_y, yB))), hy)
            sat_sel = H.mp(H.specs([pred_y, yB], b.subst(H.SELECT_AX, {"A": TV_B})), hy_p)
            sat_sel_b = b.eq_mp(b.beta_conv(sat_sel.concl), sat_sel)
            r_x_sel = H.choose(yB, ex_y, sat_sel_b)
            # rewrite (@y. R x y) to (wit x)
            r_x_wit = b.eq_mp(H.ap_term(app(R_AB, xA), b.sym(b.beta_conv(app(wit, xA)))), r_x_sel)
            return H.exists_intro(lam(fAB, H.mk_forall(xA, apps(R_AB, xA, app(fAB, xA)))), wit, H.gen(xA, r_x_wit))
        def bwd(h: Thm) -> Thm:
            hf = b.assume(H.mk_forall(xA, apps(R_AB, xA, app(fAB, xA))))
            fx = H.spec(xA, hf)
            ex_y = H.exists_intro(lam(yB, apps(R_AB, xA, yB)), app(fAB, xA), fx)
            return H.choose(fAB, h, H.gen(xA, ex_y))
        return H.gen(R_AB, H.prove_iff(lhs, rhs, fwd, bwd))

    b.export_thm(_prove_skolem())

    # [016] LEFT_EXISTS_IMP_THM: !P q. (?x. P x ==> q) = ((!x. P x) ==> q)
    def _prove_left_exists_imp() -> Thm:
        lhs = H.mk_exists(xA, H.mk_imp(app(PA, xA), q))
        rhs = H.mk_imp(H.mk_forall(xA, app(PA, xA)), q)
        def fwd(h: Thm) -> Thm:
            hx = b.assume(H.mk_imp(app(PA, xA), q))
            hall = b.assume(H.mk_forall(xA, app(PA, xA)))
            return H.choose(xA, h, H.disch(hall.concl, H.mp(hx, H.spec(xA, hall))))
        def bwd(h: Thm) -> Thm:
            # Case !x. P x = T -> q holds -> pick xA -> P xA ==> q
            # Case !x. P x = F -> ~!x. P x -> ?x. ~P x -> pick witness x with ~P x -> P x ==> q
            allP = H.mk_forall(xA, app(PA, xA))
            hT = b.assume(b.eq(allP, H.T))
            hq = H.mp(h, H.eqt_elim(hT))
            cT = H.exists_intro(lam(xA, H.mk_imp(app(PA, xA), q)), xA, H.disch(app(PA, xA), hq))
            hF = b.assume(b.eq(allP, H.F))
            # Prove ?x. ~P x by ccontr: assume ~(?x. ~P x), then by ax7 !x. ~~P x, so !x. P x -> contradiction!
            ex_notP = H.mk_exists(xA, H.mk_not(app(PA, xA)))
            h_neg = b.assume(H.mk_not(ex_notP))
            # ax7 at (\x. ~P x)
            nP = lam(xA, H.mk_not(app(PA, xA)))
            ne = H.spec(nP, H.NOT_EXISTS_THM)
            bx = b.beta_conv(app(nP, xA))
            l_rw = H.ap_term(H.NOT, H.ap_term(H.c_exists(TV_A), b.abs_thm(xA, bx)))
            r_rw = H.ap_term(H.c_forall(TV_A), b.abs_thm(xA, H.ap_term(H.NOT, bx)))
            all_nnP = b.eq_mp(b.trans(b.trans(b.sym(l_rw), ne), r_rw), h_neg)
            nnPx = H.spec(xA, all_nnP)
            Px_from_nn = H.mp(H.prove_taut(H.mk_imp(H.mk_not(H.mk_not(app(PA, xA))), app(PA, xA)), [app(PA, xA)]), nnPx)
            allP_th = H.gen(xA, Px_from_nn)
            bot = b.eq_mp(hF, allP_th)
            has_notP = H.ccontr(ex_notP, bot)
            h_nx = b.assume(H.mk_not(app(PA, xA)))
            imp_q = H.disch(app(PA, xA), H.contr(q, H.mp(H.not_elim(h_nx), b.assume(app(PA, xA)))))
            cF = H.choose(xA, has_notP, H.exists_intro(lam(xA, H.mk_imp(app(PA, xA), q)), xA, imp_q))
            return H.bool_cases(allP, cT, cF)
        return H.gens([PA, q], H.prove_iff(lhs, rhs, fwd, bwd))

    b.export_thm(_prove_left_exists_imp())

    # [017] EQ_EXT: !f g. (!x. f x = g x) ==> f = g
    def _prove_eq_ext() -> Thm:
        fe = H.specs([fAB, gAB], H.FUN_EQ_THM)
        hall = b.assume(H.mk_forall(xA, b.eq(app(fAB, xA), app(gAB, xA))))
        return H.gens([fAB, gAB], H.disch(hall.concl, b.eq_mp(b.sym(fe), hall)))

    b.export_thm(_prove_eq_ext())

    # [029] RIGHT_EXISTS_AND_THM: !p Q. (?x. p /\ Q x) = (p /\ ?x. Q x)
    def _prove_right_exists_and() -> Thm:
        lhs = H.mk_exists(xA, H.mk_and(p, app(QA, xA)))
        rhs = H.mk_and(p, H.mk_exists(xA, app(QA, xA)))
        return H.gens([p, QA], H.prove_iff(
            lhs, rhs,
            lambda h: H.choose(xA, h, H.conj(H.conjunct1(b.assume(H.mk_and(p, app(QA, xA)))), H.exists_intro(lam(xA, app(QA, xA)), xA, H.conjunct2(b.assume(H.mk_and(p, app(QA, xA))))))),
            lambda h: H.choose(xA, H.conjunct2(h), H.exists_intro(lam(xA, H.mk_and(p, app(QA, xA))), xA, H.conj(H.conjunct1(h), b.assume(app(QA, xA))))),
        ))

    RIGHT_EXISTS_AND = _prove_right_exists_and()
    b.export_thm(RIGHT_EXISTS_AND)

    # [030] NOT_FORALL_THM: !P. ~(!x. P x) = (?x. ~P x)
    def _prove_not_forall() -> Thm:
        lhs = H.mk_not(H.mk_forall(xA, app(PA, xA)))
        rhs = H.mk_exists(xA, H.mk_not(app(PA, xA)))
        def fwd(h: Thm) -> Thm:
            h_neg = b.assume(H.mk_not(rhs))
            nP = lam(xA, H.mk_not(app(PA, xA)))
            ne = H.spec(nP, H.NOT_EXISTS_THM)
            bx = b.beta_conv(app(nP, xA))
            l_rw = H.ap_term(H.NOT, H.ap_term(H.c_exists(TV_A), b.abs_thm(xA, bx)))
            r_rw = H.ap_term(H.c_forall(TV_A), b.abs_thm(xA, H.ap_term(H.NOT, bx)))
            all_nnP = b.eq_mp(b.trans(b.trans(b.sym(l_rw), ne), r_rw), h_neg)
            Px = H.mp(H.prove_taut(H.mk_imp(H.mk_not(H.mk_not(app(PA, xA))), app(PA, xA)), [app(PA, xA)]), H.spec(xA, all_nnP))
            return H.ccontr(rhs, H.mp(H.not_elim(h), H.gen(xA, Px)))
        def bwd(h: Thm) -> Thm:
            hx = b.assume(H.mk_not(app(PA, xA)))
            hall = b.assume(H.mk_forall(xA, app(PA, xA)))
            return H.choose(xA, h, H.not_intro(H.disch(hall.concl, H.mp(H.not_elim(hx), H.spec(xA, hall)))))
        return H.gen(PA, H.prove_iff(lhs, rhs, fwd, bwd))

    NOT_FORALL_THM = _prove_not_forall()
    b.export_thm(NOT_FORALL_THM)

    # [031] BOTH_FORALL_AND_L: !p Q. (p /\ !x. Q x) = !x. p /\ Q x
    def _prove_and_forall_r() -> Thm:
        lhs = H.mk_and(p, H.mk_forall(xA, app(QA, xA)))
        rhs = H.mk_forall(xA, H.mk_and(p, app(QA, xA)))
        return H.gens([p, QA], H.prove_iff(
            lhs, rhs,
            lambda h: H.gen(xA, H.conj(H.conjunct1(h), H.spec(xA, H.conjunct2(h)))),
            lambda h: H.conj(H.conjunct1(H.spec(xA, h)), H.gen(xA, H.conjunct2(H.spec(xA, h)))),
        ))

    AND_FORALL_R = _prove_and_forall_r()
    b.export_thm(AND_FORALL_R)

    # [032] RIGHT_FORALL_OR_THM: !p Q. (!x. p \/ Q x) = (p \/ !x. Q x)
    def _prove_right_forall_or() -> Thm:
        lhs = H.mk_forall(xA, H.mk_or(p, app(QA, xA)))
        rhs = H.mk_or(p, H.mk_forall(xA, app(QA, xA)))
        def fwd(h: Thm) -> Thm:
            hT = b.assume(b.eq(p, H.T))
            cT = H.disj1(H.eqt_elim(hT), H.mk_forall(xA, app(QA, xA)))
            hF = b.assume(b.eq(p, H.F))
            or_x = H.spec(xA, h)
            qx = H.disj_cases(or_x, H.contr(app(QA, xA), b.eq_mp(hF, b.assume(p))), b.assume(app(QA, xA)))
            cF = H.disj2(p, H.gen(xA, qx))
            return H.bool_cases(p, cT, cF)
        def bwd(h: Thm) -> Thm:
            return H.disj_cases(
                h,
                H.gen(xA, H.disj1(b.assume(p), app(QA, xA))),
                H.gen(xA, H.disj2(p, H.spec(xA, b.assume(H.mk_forall(xA, app(QA, xA)))))),
            )
        return H.gens([p, QA], H.prove_iff(lhs, rhs, fwd, bwd))

    b.export_thm(_prove_right_forall_or())

    # [034] LEFT_EXISTS_AND_THM: !P q. (?x. P x /\ q) = ((?x. P x) /\ q)
    def _prove_left_exists_and() -> Thm:
        lhs = H.mk_exists(xA, H.mk_and(app(PA, xA), q))
        rhs = H.mk_and(H.mk_exists(xA, app(PA, xA)), q)
        return H.gens([PA, q], H.prove_iff(
            lhs, rhs,
            lambda h: H.choose(xA, h, H.conj(H.exists_intro(lam(xA, app(PA, xA)), xA, H.conjunct1(b.assume(H.mk_and(app(PA, xA), q)))), H.conjunct2(b.assume(H.mk_and(app(PA, xA), q))))),
            lambda h: H.choose(xA, H.conjunct1(h), H.exists_intro(lam(xA, H.mk_and(app(PA, xA), q)), xA, H.conj(b.assume(app(PA, xA)), H.conjunct2(h)))),
        ))

    LEFT_EXISTS_AND = _prove_left_exists_and()
    b.export_thm(LEFT_EXISTS_AND)

    # [035] RIGHT_OR_EXISTS_THM: !p Q. (p \/ ?x. Q x) = ?x. p \/ Q x
    def _prove_right_or_exists() -> Thm:
        lhs = H.mk_or(p, H.mk_exists(xA, app(QA, xA)))
        rhs = H.mk_exists(xA, H.mk_or(p, app(QA, xA)))
        return H.gens([p, QA], H.prove_iff(
            lhs, rhs,
            lambda h: H.disj_cases(
                h,
                H.exists_intro(lam(xA, H.mk_or(p, app(QA, xA))), xA, H.disj1(b.assume(p), app(QA, xA))),
                H.choose(xA, b.assume(H.mk_exists(xA, app(QA, xA))), H.exists_intro(lam(xA, H.mk_or(p, app(QA, xA))), xA, H.disj2(p, b.assume(app(QA, xA))))),
            ),
            lambda h: H.choose(xA, h, H.disj_cases(b.assume(H.mk_or(p, app(QA, xA))), H.disj1(b.assume(p), H.mk_exists(xA, app(QA, xA))), H.disj2(p, H.exists_intro(lam(xA, app(QA, xA)), xA, b.assume(app(QA, xA)))))),
        ))

    b.export_thm(_prove_right_or_exists())

    # [036] LEFT_OR_EXISTS_THM: !P q. ((?x. P x) \/ q) = ?x. P x \/ q
    def _prove_left_or_exists() -> Thm:
        lhs = H.mk_or(H.mk_exists(xA, app(PA, xA)), q)
        rhs = H.mk_exists(xA, H.mk_or(app(PA, xA), q))
        return H.gens([PA, q], H.prove_iff(
            lhs, rhs,
            lambda h: H.disj_cases(
                h,
                H.choose(xA, b.assume(H.mk_exists(xA, app(PA, xA))), H.exists_intro(lam(xA, H.mk_or(app(PA, xA), q)), xA, H.disj1(b.assume(app(PA, xA)), q))),
                H.exists_intro(lam(xA, H.mk_or(app(PA, xA), q)), xA, H.disj2(app(PA, xA), b.assume(q))),
            ),
            lambda h: H.choose(xA, h, H.disj_cases(b.assume(H.mk_or(app(PA, xA), q)), H.disj1(H.exists_intro(lam(xA, app(PA, xA)), xA, b.assume(app(PA, xA))), q), H.disj2(H.mk_exists(xA, app(PA, xA)), b.assume(q)))),
        ))

    b.export_thm(_prove_left_or_exists())

    # [037] EXISTS_OR_THM: !P Q. (?x. P x \/ Q x) = ((?x. P x) \/ (?x. Q x))
    def _prove_exists_or() -> Thm:
        lhs = H.mk_exists(xA, H.mk_or(app(PA, xA), app(QA, xA)))
        rhs = H.mk_or(H.mk_exists(xA, app(PA, xA)), H.mk_exists(xA, app(QA, xA)))
        return H.gens([PA, QA], H.prove_iff(
            lhs, rhs,
            lambda h: H.choose(xA, h, H.disj_cases(
                b.assume(H.mk_or(app(PA, xA), app(QA, xA))),
                H.disj1(H.exists_intro(lam(xA, app(PA, xA)), xA, b.assume(app(PA, xA))), H.mk_exists(xA, app(QA, xA))),
                H.disj2(H.mk_exists(xA, app(PA, xA)), H.exists_intro(lam(xA, app(QA, xA)), xA, b.assume(app(QA, xA)))),
            )),
            lambda h: H.disj_cases(
                h,
                H.choose(xA, b.assume(H.mk_exists(xA, app(PA, xA))), H.exists_intro(lam(xA, H.mk_or(app(PA, xA), app(QA, xA))), xA, H.disj1(b.assume(app(PA, xA)), app(QA, xA)))),
                H.choose(xA, b.assume(H.mk_exists(xA, app(QA, xA))), H.exists_intro(lam(xA, H.mk_or(app(PA, xA), app(QA, xA))), xA, H.disj2(app(PA, xA), b.assume(app(QA, xA))))),
            ),
        ))

    b.export_thm(_prove_exists_or())

    # [040] MONO_EXISTS (free vars P, Q): (!x. P x ==> Q x) ==> (?x. P x) ==> (?x. Q x)
    hPQ = b.assume(H.mk_forall(xA, H.mk_imp(app(PA, xA), app(QA, xA))))
    hExP = b.assume(H.mk_exists(xA, app(PA, xA)))
    b.export_thm(H.disch(hPQ.concl, H.disch(hExP.concl, H.choose(xA, hExP, H.exists_intro(lam(xA, app(QA, xA)), xA, H.mp(H.spec(xA, hPQ), b.assume(app(PA, xA))))))))

    # [042] FORALL_AND_THM: !P Q. (!x. P x /\ Q x) = ((!x. P x) /\ (!x. Q x))
    b.export_thm(H.gens([PA, QA], H.prove_iff(
        H.mk_forall(xA, H.mk_and(app(PA, xA), app(QA, xA))),
        H.mk_and(H.mk_forall(xA, app(PA, xA)), H.mk_forall(xA, app(QA, xA))),
        lambda h: H.conj(H.gen(xA, H.conjunct1(H.spec(xA, h))), H.gen(xA, H.conjunct2(H.spec(xA, h)))),
        lambda h: H.gen(xA, H.conj(H.spec(xA, H.conjunct1(h)), H.spec(xA, H.conjunct2(h)))),
    )))

    # [043] EQ_REFL: !x. x = x
    b.export_thm(H.gen(xA, b.refl(xA)))

    # [044] UNWIND_THM2: !P y. (?x. (x = y) /\ P x) = P y
    def _prove_unwind_exists() -> Thm:
        lhs = H.mk_exists(xA, H.mk_and(b.eq(xA, yA), app(PA, xA)))
        rhs = app(PA, yA)
        return H.gens([PA, yA], H.prove_iff(
            lhs, rhs,
            lambda h: H.choose(xA, h, b.eq_mp(H.ap_term(PA, H.conjunct1(b.assume(H.mk_and(b.eq(xA, yA), app(PA, xA))))), H.conjunct2(b.assume(H.mk_and(b.eq(xA, yA), app(PA, xA)))))),
            lambda h: H.exists_intro(lam(xA, H.mk_and(b.eq(xA, yA), app(PA, xA))), yA, H.conj(b.refl(yA), h)),
        ))

    b.export_thm(_prove_unwind_exists())

    # [046] UNWIND_FORALL2: !P y. (!x. (x = y) ==> P x) = P y
    b.export_thm(H.gens([PA, yA], H.prove_iff(
        H.mk_forall(xA, H.mk_imp(b.eq(xA, yA), app(PA, xA))),
        app(PA, yA),
        lambda h: H.mp(H.spec(yA, h), b.refl(yA)),
        lambda h: H.gen(xA, H.disch(b.eq(xA, yA), b.eq_mp(H.ap_term(PA, b.sym(b.assume(b.eq(xA, yA)))), h))),
    )))

    # [047] LEFT_FORALL_OR_THM: !P q. (!x. P x \/ q) = ((!x. P x) \/ q)
    def _prove_left_forall_or() -> Thm:
        lhs = H.mk_forall(xA, H.mk_or(app(PA, xA), q))
        rhs = H.mk_or(H.mk_forall(xA, app(PA, xA)), q)
        def fwd(h: Thm) -> Thm:
            hT = b.assume(b.eq(q, H.T))
            cT = H.disj2(H.mk_forall(xA, app(PA, xA)), H.eqt_elim(hT))
            hF = b.assume(b.eq(q, H.F))
            px = H.disj_cases(H.spec(xA, h), b.assume(app(PA, xA)), H.contr(app(PA, xA), b.eq_mp(hF, b.assume(q))))
            return H.bool_cases(q, cT, H.disj1(H.gen(xA, px), q))
        def bwd(h: Thm) -> Thm:
            return H.disj_cases(
                h,
                H.gen(xA, H.disj1(H.spec(xA, b.assume(H.mk_forall(xA, app(PA, xA)))), q)),
                H.gen(xA, H.disj2(app(PA, xA), b.assume(q))),
            )
        return H.gens([PA, q], H.prove_iff(lhs, rhs, fwd, bwd))

    b.export_thm(_prove_left_forall_or())

    # [048] EXISTS_REFL: !x. ?y. y = x
    b.export_thm(H.gen(xA, H.exists_intro(lam(yA, b.eq(yA, xA)), xA, b.refl(xA))))

    # [049] LEFT_AND_FORALL_THM: !P q. ((!x. P x) /\ q) = !x. P x /\ q
    LEFT_AND_FORALL = H.gens([PA, q], H.prove_iff(
        H.mk_and(H.mk_forall(xA, app(PA, xA)), q),
        H.mk_forall(xA, H.mk_and(app(PA, xA), q)),
        lambda h: H.gen(xA, H.conj(H.spec(xA, H.conjunct1(h)), H.conjunct2(h))),
        lambda h: H.conj(H.gen(xA, H.conjunct1(H.spec(xA, h))), H.conjunct2(H.spec(xA, h))),
    ))
    b.export_thm(LEFT_AND_FORALL)

    # [050] LEFT_FORALL_IMP_THM: !P q. (!x. P x ==> q) = ((?x. P x) ==> q)
    LEFT_FORALL_IMP = H.gens([PA, q], H.prove_iff(
        H.mk_forall(xA, H.mk_imp(app(PA, xA), q)),
        H.mk_imp(H.mk_exists(xA, app(PA, xA)), q),
        lambda h: H.disch(H.mk_exists(xA, app(PA, xA)), H.choose(xA, b.assume(H.mk_exists(xA, app(PA, xA))), H.mp(H.spec(xA, h), b.assume(app(PA, xA))))),
        lambda h: H.gen(xA, H.disch(app(PA, xA), H.mp(h, H.exists_intro(lam(xA, app(PA, xA)), xA, b.assume(app(PA, xA)))))),
    ))
    b.export_thm(LEFT_FORALL_IMP)

    # [051] COND_CONG: !P Q x x' y y'. (P = Q) /\ (Q ==> x = x') /\ (~Q ==> y = y') ==> (COND P x y = COND Q x' y')
    def _prove_cond_cong() -> Thm:
        x1, x2, y1, y2 = Var("x1", TV_A), Var("x2", TV_A), Var("y1", TV_A), Var("y2", TV_A)
        hyp_tm = H.mk_and(b.eq(p, q), H.mk_and(H.mk_imp(q, b.eq(x1, x2)), H.mk_imp(H.mk_not(q), b.eq(y1, y2))))
        h = b.assume(hyp_tm)
        p_eq_q = H.conjunct1(h)
        hq_x = H.conjunct1(H.conjunct2(h))
        hnq_y = H.conjunct2(H.conjunct2(h))
        cc = Const(COND_c.name, arr(BOOL, arr(TV_A, arr(TV_A, TV_A))), COND_c.prov)
        # Case q = T
        hqT = b.assume(b.eq(q, H.T))
        hpT = b.trans(p_eq_q, hqT)
        lhsT = b.trans(H.ap_thm(H.ap_thm(H.ap_term(cc, hpT), x1), y1), H.specs([x1, y1], COND_T))
        rhsT = b.trans(H.ap_thm(H.ap_thm(H.ap_term(cc, hqT), x2), y2), H.specs([x2, y2], COND_T))
        cT = b.trans(b.trans(lhsT, H.mp(hq_x, H.eqt_elim(hqT))), b.sym(rhsT))
        # Case q = F
        hqF = b.assume(b.eq(q, H.F))
        hpF = b.trans(p_eq_q, hqF)
        lhsF = b.trans(H.ap_thm(H.ap_thm(H.ap_term(cc, hpF), x1), y1), H.specs([x1, y1], COND_F))
        rhsF = b.trans(H.ap_thm(H.ap_thm(H.ap_term(cc, hqF), x2), y2), H.specs([x2, y2], COND_F))
        cF = b.trans(b.trans(lhsF, H.mp(hnq_y, H.eqf_elim(hqF))), b.sym(rhsF))
        return H.gens([p, q, x1, x2, y1, y2], H.disch(hyp_tm, H.bool_cases(q, cT, cF)))

    b.export_thm(_prove_cond_cong())

    # [053] COND_RAND: !f b x y. f (COND b x y) = COND b (f x) (f y)
    def _prove_cond_rand() -> Thm:
        ccA = Const(COND_c.name, arr(BOOL, arr(TV_A, arr(TV_A, TV_A))), COND_c.prov)
        ccB = Const(COND_c.name, arr(BOOL, arr(TV_B, arr(TV_B, TV_B))), COND_c.prov)
        hT = b.assume(b.eq(p, H.T))
        lT = H.ap_term(fAB, b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccA, hT), t1), t2), H.specs([t1, t2], COND_T)))
        rT = b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccB, hT), app(fAB, t1)), app(fAB, t2)), H.specs([app(fAB, t1), app(fAB, t2)], b.subst(COND_T, {"A": TV_B})))
        hF = b.assume(b.eq(p, H.F))
        lF = H.ap_term(fAB, b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccA, hF), t1), t2), H.specs([t1, t2], COND_F)))
        rF = b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccB, hF), app(fAB, t1)), app(fAB, t2)), H.specs([app(fAB, t1), app(fAB, t2)], b.subst(COND_F, {"A": TV_B})))
        return H.gens([fAB, p, t1, t2], H.bool_cases(p, b.trans(lT, b.sym(rT)), b.trans(lF, b.sym(rF))))

    b.export_thm(_prove_cond_rand())

    # [054] BETA_THM: !f x. (\y. f y) x = f x
    b.export_thm(H.gens([fAB, xA], b.beta_conv(app(lam(yA, app(fAB, yA)), xA))))

    # [055] BOTH_EXISTS_IMP_AND: !P q. (((?x. P x) ==> q) = !x. P x ==> q) /\ (((?x. P x) /\ q) = ?x. P x /\ q) /\ ((q /\ ?x. P x) = ?x. q /\ P x)
    b.export_thm(H.gens([PA, q], H.conj(
        b.sym(H.specs([PA, q], LEFT_FORALL_IMP)),
        H.conj(b.sym(H.specs([PA, q], LEFT_EXISTS_AND)), b.sym(H.specs([q, PA], RIGHT_EXISTS_AND))),
    )))

    # [058] SELECT_REFL: !x. (@y. x = y) = x
    def _prove_select_refl() -> Thm:
        pred = lam(yA, b.eq(xA, yA))
        px = b.eq_mp(b.sym(b.beta_conv(app(pred, xA))), b.refl(xA))
        sat = H.mp(H.specs([pred, xA], H.SELECT_AX), px)
        return H.gen(xA, b.sym(b.eq_mp(b.beta_conv(sat.concl), sat)))

    b.export_thm(_prove_select_refl())

    # [059] EXISTS_SIMP: !p. (?x:A. p) = p
    b.export_thm(H.gen(p, H.prove_iff(
        H.mk_exists(xA, p), p,
        lambda h: H.choose(xA, h, b.assume(p)),
        lambda h: H.exists_intro(lam(xA, p), xA, h),
    )))

    # [060] EXISTS_UNIQUE_THM (free var P): (?!x. P x) = (?x. P x) /\ (!x y. P x /\ P y ==> x = y)
    def _prove_eu_thm() -> Thm:
        euP = H.ap_thm(EU_def, lam(xA, app(PA, xA)))
        euP2 = b.trans(euP, b.beta_conv(b.dest_eq(euP.concl)[1]))
        # Rewrite (\x. P x) x -> P x inside RHS
        bx = b.beta_conv(app(lam(xA, app(PA, xA)), xA))
        by = b.beta_conv(app(lam(xA, app(PA, xA)), yA))
        and_rw = b.app_thm(H.ap_term(H.AND, bx), by)
        imp_rw = H.ap_thm(H.ap_term(H.IMP, and_rw), b.eq(xA, yA))
        fa_rw = H.ap_term(H.c_forall(TV_A), b.abs_thm(xA, H.ap_term(H.c_forall(TV_A), b.abs_thm(yA, imp_rw))))
        rhs_rw = H.ap_term(app(H.AND, H.mk_exists(xA, app(PA, xA))), fa_rw)
        return b.trans(euP2, rhs_rw)

    EU_THM = _prove_eu_thm()
    b.export_thm(EU_THM)

    # [061] K_BETA: !x y. (\z. x) y = x
    b.export_thm(H.gens([xB, yA], b.beta_conv(app(lam(zA, xB), yA))))

    # [068] EQ_TRANS: !x y z. (x = y) /\ (y = z) ==> (x = z)
    h_et = b.assume(H.mk_and(b.eq(xA, yA), b.eq(yA, zA)))
    b.export_thm(H.gens([xA, yA, zA], H.disch(h_et.concl, b.trans(H.conjunct1(h_et), H.conjunct2(h_et)))))

    # [069] EQ_SYM: !x y. (x = y) ==> (y = x)
    h_es = b.assume(b.eq(xA, yA))
    b.export_thm(H.gens([xA, yA], H.disch(h_es.concl, b.sym(h_es))))

    # [071] LEFT_COMM: !f. (!x y z. f x (f y z) = f (f x y) z) ==> (!x y. f x y = f y x) ==> !x y z. f x (f y z) = f y (f x z)
    def _prove_left_comm() -> Thm:
        op = Var("f", arr(TV_A, arr(TV_A, TV_A)))
        h_assoc = b.assume(H.mk_foralls([xA, yA, zA], b.eq(apps(op, xA, apps(op, yA, zA)), apps(op, apps(op, xA, yA), zA))))
        h_comm = b.assume(H.mk_foralls([xA, yA], b.eq(apps(op, xA, yA), apps(op, yA, xA))))
        e1 = H.specs([xA, yA, zA], h_assoc)  # f x (f y z) = f (f x y) z
        e2 = H.ap_thm(H.ap_term(op, H.specs([xA, yA], h_comm)), zA)  # f (f x y) z = f (f y x) z
        e3 = b.sym(H.specs([yA, xA, zA], h_assoc))  # f (f y x) z = f y (f x z)
        return H.gen(op, H.disch(h_assoc.concl, H.disch(h_comm.concl, H.gens([xA, yA, zA], b.trans(b.trans(e1, e2), e3)))))

    b.export_thm(_prove_left_comm())

    # [072] COND_ID: !b x. COND b x x = x
    ccA = Const(COND_c.name, arr(BOOL, arr(TV_A, arr(TV_A, TV_A))), COND_c.prov)
    hT = b.assume(b.eq(p, H.T))
    hF = b.assume(b.eq(p, H.F))
    b.export_thm(H.gens([p, xA], H.bool_cases(
        p,
        b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccA, hT), xA), xA), H.specs([xA, xA], COND_T)),
        b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccA, hF), xA), xA), H.specs([xA, xA], COND_F)),
    )))

    # [074] COND_RATOR: !b f g x. (COND b f g) x = COND b (f x) (g x)
    ccF = Const(COND_c.name, arr(BOOL, arr(arr(TV_A, TV_B), arr(arr(TV_A, TV_B), arr(TV_A, TV_B)))), COND_c.prov)
    ccB = Const(COND_c.name, arr(BOOL, arr(TV_B, arr(TV_B, TV_B))), COND_c.prov)
    lT = H.ap_thm(b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccF, hT), fAB), gAB), H.specs([fAB, gAB], b.subst(COND_T, {"A": arr(TV_A, TV_B)}))), xA)
    rT = b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccB, hT), app(fAB, xA)), app(gAB, xA)), H.specs([app(fAB, xA), app(gAB, xA)], b.subst(COND_T, {"A": TV_B})))
    lF = H.ap_thm(b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccF, hF), fAB), gAB), H.specs([fAB, gAB], b.subst(COND_F, {"A": arr(TV_A, TV_B)}))), xA)
    rF = b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccB, hF), app(fAB, xA)), app(gAB, xA)), H.specs([app(fAB, xA), app(gAB, xA)], b.subst(COND_F, {"A": TV_B})))
    b.export_thm(H.gens([p, fAB, gAB, xA], H.bool_cases(p, b.trans(lT, b.sym(rT)), b.trans(lF, b.sym(rF)))))

    # [078] RIGHT_FORALL_IMP_THM: !p Q. (!x. p ==> Q x) = (p ==> !x. Q x)
    RIGHT_FORALL_IMP = H.gens([p, QA], H.prove_iff(
        H.mk_forall(xA, H.mk_imp(p, app(QA, xA))),
        H.mk_imp(p, H.mk_forall(xA, app(QA, xA))),
        lambda h: H.disch(p, H.gen(xA, H.mp(H.spec(xA, h), b.assume(p)))),
        lambda h: H.gen(xA, H.disch(p, H.spec(xA, H.mp(h, b.assume(p))))),
    ))
    b.export_thm(RIGHT_FORALL_IMP)

    # [084] TYPE_DEFINITION_THM: !P. (?rep. TYPE_DEFINITION P rep) ==> (?rep abs. (!a. abs (rep a) = a) /\ (!r. P r = (rep (abs r) = r)))
    def _prove_type_definition_thm() -> Thm:
        abs_AB = Var("abs", arr(TV_A, TV_B))
        td_app = apps(TD_c, PA, rep_BA)
        e1 = H.ap_thm(TD_def, PA)
        e2 = b.trans(e1, b.beta_conv(b.dest_eq(e1.concl)[1]))
        e3 = H.ap_thm(e2, rep_BA)
        td_exp = b.trans(e3, b.beta_conv(b.dest_eq(e3.concl)[1]))
        h_ex = b.assume(H.mk_exists(rep_BA, td_app))
        h_td = b.eq_mp(td_exp, b.assume(td_app))
        h_inj = H.conjunct1(h_td)
        h_surj = H.conjunct2(h_td)
        # Define abs_wit = \r. @a. r = rep a
        abs_wit = lam(xA, H.mk_sel(xB, b.eq(xA, app(rep_BA, xB))))
        # 1. !a. abs_wit (rep a) = a
        pred_ra = lam(xB, b.eq(app(rep_BA, yB), app(rep_BA, xB)))
        wit_ra = b.eq_mp(b.sym(b.beta_conv(app(pred_ra, yB))), b.refl(app(rep_BA, yB)))
        sel_ra = H.mp(H.specs([pred_ra, yB], b.subst(H.SELECT_AX, {"A": TV_B})), wit_ra)
        sel_ra_b = b.eq_mp(b.beta_conv(sel_ra.concl), sel_ra)  # rep yB = rep (@xB. rep yB = rep xB)
        sel_eq_y = H.mp(H.specs([app(H.c_sel(TV_B), pred_ra), yB], h_inj), b.sym(sel_ra_b))
        abs_rep_y = b.trans(b.beta_conv(app(abs_wit, app(rep_BA, yB))), sel_eq_y)
        part1 = H.gen(yB, abs_rep_y)
        # 2. !r. P r = (rep (abs_wit r) = r)
        # ->: P r ==> ?a. r = rep a ==> choose a, SELECT_AX gives r = rep (@a. r = rep a), sym + abs_wit beta!
        pred_r = lam(xB, b.eq(xA, app(rep_BA, xB)))
        def p_to_rep(hPr: Thm) -> Thm:
            ex_a = b.eq_mp(H.spec(xA, h_surj), hPr)
            ha = b.assume(b.eq(xA, app(rep_BA, xB)))
            ha_p = b.eq_mp(b.sym(b.beta_conv(app(pred_r, xB))), ha)
            sat = H.mp(H.specs([pred_r, xB], b.subst(H.SELECT_AX, {"A": TV_B})), ha_p)
            sat_b = b.eq_mp(b.beta_conv(sat.concl), sat)  # xA = rep (@xB. xA = rep xB)
            r_eq = H.choose(xB, ex_a, b.sym(sat_b))
            return b.eq_mp(H.ap_thm(H.ap_term(Const("=", arr(TV_A, arr(TV_A, BOOL))), H.ap_term(rep_BA, b.sym(b.beta_conv(app(abs_wit, xA))))), xA), r_eq)
        def rep_to_p(hRep: Thm) -> Thm:
            ex_a = H.exists_intro(lam(xB, b.eq(xA, app(rep_BA, xB))), app(abs_wit, xA), b.sym(hRep))
            return b.eq_mp(b.sym(H.spec(xA, h_surj)), ex_a)
        part2 = H.gen(xA, H.prove_iff(app(PA, xA), b.eq(app(rep_BA, app(abs_wit, xA)), xA), p_to_rep, rep_to_p))
        both = H.conj(part1, part2)
        ex_abs = H.exists_intro(
            lam(abs_AB, H.mk_and(H.mk_forall(yB, b.eq(app(abs_AB, app(rep_BA, yB)), yB)), H.mk_forall(xA, b.eq(app(PA, xA), b.eq(app(rep_BA, app(abs_AB, xA)), xA))))),
            abs_wit, both,
        )
        ex_both = H.exists_intro(
            lam(rep_BA, ex_abs.concl),
            rep_BA, ex_abs,
        )
        return H.gen(PA, H.disch(h_ex.concl, H.choose(rep_BA, h_ex, ex_both)))

    b.export_thm(_prove_type_definition_thm())

    # [086] SELECT_ELIM_THM: !P Q. (?x. P x) /\ (!x. P x ==> Q x) ==> Q (@ P)
    h_se = b.assume(H.mk_and(H.mk_exists(xA, app(PA, xA)), H.mk_forall(xA, H.mk_imp(app(PA, xA), app(QA, xA)))))
    p_sel = H.choose(xA, H.conjunct1(h_se), H.mp(H.specs([PA, xA], H.SELECT_AX), b.assume(app(PA, xA))))
    b.export_thm(H.gens([PA, QA], H.disch(h_se.concl, H.mp(H.spec(app(H.c_sel(TV_A), PA), H.conjunct2(h_se)), p_sel))))

    # [087] SELECT_REFL_2: !x. (@y. y = x) = x
    pred_yx = lam(yA, b.eq(yA, xA))
    sat_yx = H.mp(H.specs([pred_yx, xA], H.SELECT_AX), b.eq_mp(b.sym(b.beta_conv(app(pred_yx, xA))), b.refl(xA)))
    b.export_thm(H.gen(xA, b.eq_mp(b.beta_conv(sat_yx.concl), sat_yx)))

    # [088] EXISTS_IMP_EQ: !P y. (!x. (x = y) ==> P x) ==> (? P)
    h_eie = b.assume(H.mk_forall(xA, H.mk_imp(b.eq(xA, yA), app(PA, xA))))
    b.export_thm(H.gens([PA, yA], H.disch(h_eie.concl, H.exists_intro(PA, yA, H.mp(H.spec(yA, h_eie), b.refl(yA))))))

    # [089] BOOL_FUN_INDUCT / PAIR_BOOL: !x y. ?f:bool->A. f T = x /\ f F = y
    fbA = Var("f", arr(BOOL, TV_A))
    wit_bA = lam(t, mk_cond(t, xA, yA))
    eT_w = b.trans(b.beta_conv(app(wit_bA, H.T)), H.specs([xA, yA], COND_T))
    eF_w = b.trans(b.beta_conv(app(wit_bA, H.F)), H.specs([xA, yA], COND_F))
    b.export_thm(H.gens([xA, yA], H.exists_intro(lam(fbA, H.mk_and(b.eq(app(fbA, H.T), xA), b.eq(app(fbA, H.F), yA))), wit_bA, H.conj(eT_w, eF_w))))

    # [094] SELECT_THM: !P. P (@x. P x) = ?x. P x
    def _prove_select_thm() -> Thm:
        pred = lam(xA, app(PA, xA))
        lhs = app(PA, app(H.c_sel(TV_A), pred))
        rhs = H.mk_exists(xA, app(PA, xA))
        def fwd(h: Thm) -> Thm:
            return H.exists_intro(pred, app(H.c_sel(TV_A), pred), h)
        def bwd(h: Thm) -> Thm:
            hx = b.assume(app(PA, xA))
            sat = H.mp(H.specs([pred, xA], H.SELECT_AX), b.eq_mp(b.sym(b.beta_conv(app(pred, xA))), hx))
            return H.choose(xA, h, b.eq_mp(b.beta_conv(sat.concl), sat))
        return H.gen(PA, H.prove_iff(lhs, rhs, fwd, bwd))

    b.export_thm(_prove_select_thm())

    # [095] SELECT_UNIQUE: !P y. (!x. P x = (x = y)) ==> (@ P) = y
    h_su = b.assume(H.mk_forall(xA, b.eq(app(PA, xA), b.eq(xA, yA))))
    Py_holds = b.eq_mp(b.sym(H.spec(yA, h_su)), b.refl(yA))
    Psel = H.mp(H.specs([PA, yA], H.SELECT_AX), Py_holds)
    b.export_thm(H.gens([PA, yA], H.disch(h_su.concl, b.eq_mp(H.spec(app(H.c_sel(TV_A), PA), h_su), Psel))))

    # [096] RIGHT_EXISTS_IMP_THM: !p Q. (?x. p ==> Q x) = (p ==> ?x. Q x)
    def _prove_right_exists_imp() -> Thm:
        lhs = H.mk_exists(xA, H.mk_imp(p, app(QA, xA)))
        rhs = H.mk_imp(p, H.mk_exists(xA, app(QA, xA)))
        def fwd(h: Thm) -> Thm:
            hx = b.assume(H.mk_imp(p, app(QA, xA)))
            return H.disch(p, H.choose(xA, h, H.exists_intro(lam(xA, app(QA, xA)), xA, H.mp(hx, b.assume(p)))))
        def bwd(h: Thm) -> Thm:
            hT = b.assume(b.eq(p, H.T))
            cT = H.choose(xA, H.mp(h, H.eqt_elim(hT)), H.exists_intro(lam(xA, H.mk_imp(p, app(QA, xA))), xA, H.disch(p, b.assume(app(QA, xA)))))
            hF = b.assume(b.eq(p, H.F))
            cF = H.exists_intro(lam(xA, H.mk_imp(p, app(QA, xA))), xA, H.disch(p, H.contr(app(QA, xA), b.eq_mp(hF, b.assume(p)))))
            return H.bool_cases(p, cT, cF)
        return H.gens([p, QA], H.prove_iff(lhs, rhs, fwd, bwd))

    b.export_thm(_prove_right_exists_imp())

    # [097] EXISTS_UNIQUE_F: (?!x:A. F) = F
    def _prove_eu_f() -> Thm:
        euf = H.ap_thm(EU_def, lam(xA, H.F))
        euf2 = b.trans(euf, b.beta_conv(b.dest_eq(euf.concl)[1]))
        h = b.assume(b.dest_eq(euf2.concl)[0])
        exF = H.conjunct1(b.eq_mp(euf2, h))
        bot = H.choose(xA, exF, b.assume(H.F))
        return H.eqf_intro(H.not_intro(H.disch(h.concl, bot)))

    b.export_thm(_prove_eu_f())

    # [098] BOTH_FORALL_IMP_AND: !P q. ((q ==> !x. P x) = !x. q ==> P x) /\ (((!x. P x) /\ q) = !x. P x /\ q) /\ ((q /\ !x. P x) = !x. q /\ P x)
    b.export_thm(H.gens([PA, q], H.conj(
        b.sym(H.specs([q, PA], RIGHT_FORALL_IMP)),
        H.conj(H.specs([PA, q], LEFT_AND_FORALL), H.specs([q, PA], AND_FORALL_R)),
    )))

    # [099] MONO_ALL (free vars P, Q): (!x. P x ==> Q x) ==> (!x. P x) ==> (!x. Q x)
    hAllP = b.assume(H.mk_forall(xA, app(PA, xA)))
    b.export_thm(H.disch(hPQ.concl, H.disch(hAllP.concl, H.gen(xA, H.mp(H.spec(xA, hPQ), H.spec(xA, hAllP))))))

    # [100] EXISTS_UNIQUE_REFL: !x. ?!y. y = x
    def _prove_eu_refl() -> Thm:
        pred = lam(yA, b.eq(yA, xA))
        eu1 = b.trans(H.ap_thm(EU_def, pred), b.beta_conv(app(b.dest_eq(EU_def.concl)[1], pred)))
        ex_part = H.exists_intro(pred, xA, b.refl(xA))
        u1, u2 = Var("u1", TV_A), Var("u2", TV_A)
        h_uu = b.assume(H.mk_and(app(pred, u1), app(pred, u2)))
        e1 = b.eq_mp(b.beta_conv(app(pred, u1)), H.conjunct1(h_uu))
        e2 = b.eq_mp(b.beta_conv(app(pred, u2)), H.conjunct2(h_uu))
        uniq_part = H.gens([u1, u2], H.disch(h_uu.concl, b.trans(e1, b.sym(e2))))
        return H.gen(xA, b.eq_mp(b.sym(eu1), H.conj(ex_part, uniq_part)))

    b.export_thm(_prove_eu_refl())

    # [101] FORALL_BOOL (free var P): (!x:bool. P x) = P T /\ P F
    def _prove_forall_bool() -> Thm:
        lhs = H.mk_forall(t, app(Pbool, t))
        rhs = H.mk_and(app(Pbool, H.T), app(Pbool, H.F))
        def bwd(h: Thm) -> Thm:
            hT = b.assume(b.eq(t, H.T))
            hF = b.assume(b.eq(t, H.F))
            return H.gen(t, H.bool_cases(t, b.eq_mp(H.ap_term(Pbool, b.sym(hT)), H.conjunct1(h)), b.eq_mp(H.ap_term(Pbool, b.sym(hF)), H.conjunct2(h))))
        return H.prove_iff(lhs, rhs, lambda h: H.conj(H.spec(H.T, h), H.spec(H.F, h)), bwd)

    b.export_thm(_prove_forall_bool())

    # [102] LET_CONG: !f g x y. (x = y) /\ (!z. (z = y) ==> f z = g z) ==> LET f x = LET g y
    def _prove_let_cong() -> Thm:
        hyp = H.mk_and(b.eq(xA, yA), H.mk_forall(zA, H.mk_imp(b.eq(zA, yA), b.eq(app(fAB, zA), app(gAB, zA)))))
        h = b.assume(hyp)
        x_eq_y = H.conjunct1(h)
        fy_eq_gy = H.mp(H.spec(yA, H.conjunct2(h)), b.refl(yA))
        fx_eq_gy = b.trans(H.ap_term(fAB, x_eq_y), fy_eq_gy)
        res = b.trans(b.trans(let_beta(fAB, xA), fx_eq_gy), b.sym(let_beta(gAB, yA)))
        return H.gens([fAB, gAB, xA, yA], H.disch(hyp, res))

    b.export_thm(_prove_let_cong())

    # [103] RES_FORALL_CONG (free vars P, Q, f, g)
    def _prove_rf_cong() -> Thm:
        f_a = Var("f", arr(TV_A, BOOL))
        g_a = Var("g", arr(TV_A, BOOL))
        hPQ_eq = b.assume(b.eq(PA, QA))
        hfg = b.assume(H.mk_forall(xA, H.mk_imp(mk_in(xA, QA), b.eq(app(f_a, xA), app(g_a, xA)))))
        in_eq = H.ap_term(app(Const(IN_c.name, arr(TV_A, arr(arr(TV_A, BOOL), BOOL)), IN_c.prov), xA), hPQ_eq)
        # (x IN P ==> f x) = (x IN Q ==> g x)
        def eq_x() -> Thm:
            hT = b.assume(b.eq(mk_in(xA, QA), H.T))
            inP_T = b.trans(in_eq, hT)
            fg_x = H.mp(H.spec(xA, hfg), H.eqt_elim(hT))
            l1 = H.ap_thm(H.ap_term(H.IMP, inP_T), app(f_a, xA))
            l2 = H.ap_term(app(H.IMP, H.T), fg_x)
            l3 = H.ap_thm(H.ap_term(H.IMP, b.sym(hT)), app(g_a, xA))
            cT = b.trans(b.trans(l1, l2), l3)
            hF = b.assume(b.eq(mk_in(xA, QA), H.F))
            inP_F = b.trans(in_eq, hF)
            cF1 = b.trans(H.ap_thm(H.ap_term(H.IMP, inP_F), app(f_a, xA)), H.prove_taut(b.eq(H.mk_imp(H.F, app(f_a, xA)), H.T), [app(f_a, xA)]))
            cF2 = b.trans(H.ap_thm(H.ap_term(H.IMP, hF), app(g_a, xA)), H.prove_taut(b.eq(H.mk_imp(H.F, app(g_a, xA)), H.T), [app(g_a, xA)]))
            return H.bool_cases(mk_in(xA, QA), cT, b.trans(cF1, b.sym(cF2)))
        all_eq = H.ap_term(H.c_forall(TV_A), b.abs_thm(xA, eq_x()))
        full = b.trans(b.trans(rf_beta(PA, f_a), all_eq), b.sym(rf_beta(QA, g_a)))
        return H.disch(hPQ_eq.concl, H.disch(hfg.concl, full))

    b.export_thm(_prove_rf_cong())

    # [105] RES_FORALL_TRUE (free var P): RES_FORALL P (\x. T) = T
    rf_T = rf_beta(PA, lam(xA, H.T))
    # RHS is !x. x IN P ==> (\x. T) x; reduce (\x. T) x -> T
    bx_T = b.beta_conv(app(lam(xA, H.T), xA))
    imp_T = b.eq_mp(b.sym(H.ap_term(app(H.IMP, mk_in(xA, PA)), bx_T)), H.disch(mk_in(xA, PA), H.TRUTH))
    b.export_thm(b.trans(rf_T, H.eqt_intro(H.gen(xA, imp_T))))

    # [106] RES_EXISTS_FALSE (free var P): RES_EXISTS P (\x. F) = F
    re_F = re_beta(PA, lam(xA, H.F))
    h_reF = b.assume(b.dest_eq(re_F.concl)[0])
    ex_body = b.eq_mp(re_F, h_reF)
    h_c = b.assume(H.mk_and(mk_in(xA, PA), app(lam(xA, H.F), xA)))
    bot_re = b.eq_mp(b.beta_conv(app(lam(xA, H.F), xA)), H.conjunct2(h_c))
    b.export_thm(H.eqf_intro(H.not_intro(H.disch(h_reF.concl, H.choose(xA, ex_body, bot_re)))))

    # [107] COND_EQ_THM (free vars x, t1, t2, v): (COND x t1 t2 = v) = ((x = T) /\ (t1 = v) \/ (x = F) /\ (t2 = v))
    def _prove_cond_eq() -> Thm:
        lhs = b.eq(mk_cond(x_b, t1, t2), v)
        rhs = H.mk_or(H.mk_and(b.eq(x_b, H.T), b.eq(t1, v)), H.mk_and(b.eq(x_b, H.F), b.eq(t2, v)))
        hT = b.assume(b.eq(x_b, H.T))
        lT = H.ap_thm(H.ap_term(Const("=", arr(TV_A, arr(TV_A, BOOL))), b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccA, hT), t1), t2), H.specs([t1, t2], COND_T))), v)
        rT_atom = b.eq(t1, v)
        rT = H.prove_taut(b.eq(rT_atom, H.mk_or(H.mk_and(H.T, rT_atom), H.mk_and(H.F, b.eq(t2, v)))), [rT_atom, b.eq(t2, v)])
        # Rewrite x = T -> T and x = F -> F inside rhs
        xT_T = b.trans(H.ap_thm(H.ap_term(Const("=", arr(BOOL, arr(BOOL, BOOL))), hT), H.T), H.T_EQ_T)
        xF_F = b.trans(H.ap_thm(H.ap_term(Const("=", arr(BOOL, arr(BOOL, BOOL))), hT), H.F), H.T_EQ_F)
        rhs_T = b.app_thm(H.ap_term(H.OR, H.ap_thm(H.ap_term(H.AND, xT_T), rT_atom)), H.ap_thm(H.ap_term(H.AND, xF_F), b.eq(t2, v)))
        cT = b.trans(b.trans(lT, rT), b.sym(rhs_T))

        hF = b.assume(b.eq(x_b, H.F))
        lF = H.ap_thm(H.ap_term(Const("=", arr(TV_A, arr(TV_A, BOOL))), b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccA, hF), t1), t2), H.specs([t1, t2], COND_F))), v)
        rF_atom = b.eq(t2, v)
        rF = H.prove_taut(b.eq(rF_atom, H.mk_or(H.mk_and(H.F, b.eq(t1, v)), H.mk_and(H.T, rF_atom))), [b.eq(t1, v), rF_atom])
        xT_F = b.trans(H.ap_thm(H.ap_term(Const("=", arr(BOOL, arr(BOOL, BOOL))), hF), H.T), H.F_EQ_T)
        xF_T = b.trans(H.ap_thm(H.ap_term(Const("=", arr(BOOL, arr(BOOL, BOOL))), hF), H.F), H.F_EQ_F)
        rhs_F = b.app_thm(H.ap_term(H.OR, H.ap_thm(H.ap_term(H.AND, xT_F), b.eq(t1, v))), H.ap_thm(H.ap_term(H.AND, xF_T), rF_atom))
        cF = b.trans(b.trans(lF, rF), b.sym(rhs_F))
        return H.bool_cases(x_b, cT, cF)

    b.export_thm(_prove_cond_eq())

    # [110] LET_RAND (free vars P, N, M): P (LET (\x. N x) M) = LET (\x. P (N x)) M
    P_BC = Var("P", arr(TV_B, TV_C))
    N_AB = Var("N", arr(TV_A, TV_B))
    M_A = Var("M", TV_A)
    lhs_110 = H.ap_term(P_BC, b.trans(let_beta(lam(xA, app(N_AB, xA)), M_A), b.beta_conv(app(lam(xA, app(N_AB, xA)), M_A))))
    rhs_110 = b.trans(let_beta(lam(xA, app(P_BC, app(N_AB, xA))), M_A), b.beta_conv(app(lam(xA, app(P_BC, app(N_AB, xA))), M_A)))
    b.export_thm(b.trans(lhs_110, b.sym(rhs_110)))

    # [118] FORALL_NOT_EXISTS: !P. (!x. P x) = ~(?x. ~P x)
    def _prove_forall_not_exists() -> Thm:
        nf = H.spec(PA, NOT_FORALL_THM)  # ~(!x. P x) = ?x. ~P x
        allP = H.mk_forall(xA, app(PA, xA))
        # !x. P x = ~~(!x. P x) = ~(?x. ~P x)
        nn = H.prove_taut(b.eq(allP, H.mk_not(H.mk_not(allP))), [allP])
        return H.gen(PA, b.trans(nn, H.ap_term(H.NOT, nf)))

    b.export_thm(_prove_forall_not_exists())

    # [119] COND_NEG (free vars g, t, e): COND g t e = COND (~g) e t
    g_b = Var("g", BOOL)
    t_A = Var("t", TV_A)
    e_A = Var("e", TV_A)
    hT_g = b.assume(b.eq(g_b, H.T))
    ng_F = b.trans(H.ap_term(H.NOT, hT_g), H.NOT_T)
    lT_g = b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccA, hT_g), t_A), e_A), H.specs([t_A, e_A], COND_T))
    rT_g = b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccA, ng_F), e_A), t_A), H.specs([e_A, t_A], COND_F))
    hF_g = b.assume(b.eq(g_b, H.F))
    ng_T = b.trans(H.ap_term(H.NOT, hF_g), H.NOT_F)
    lF_g = b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccA, hF_g), t_A), e_A), H.specs([t_A, e_A], COND_F))
    rF_g = b.trans(H.ap_thm(H.ap_thm(H.ap_term(ccA, ng_T), e_A), t_A), H.specs([e_A, t_A], COND_T))
    b.export_thm(H.bool_cases(g_b, b.trans(lT_g, b.sym(rT_g)), b.trans(lF_g, b.sym(rF_g))))

    # [121] DISJ_EQ_CONG: !P x y. (~(x = y) \/ P x) = (~(x = y) \/ P y)
    def _prove_disj_eq_cong() -> Thm:
        eqxy = b.eq(xA, yA)
        lhs = H.mk_or(H.mk_not(eqxy), app(PA, xA))
        rhs = H.mk_or(H.mk_not(eqxy), app(PA, yA))
        hT = b.assume(b.eq(eqxy, H.T))
        px_py = H.ap_term(PA, H.eqt_elim(hT))
        cT = H.ap_term(app(H.OR, H.mk_not(eqxy)), px_py)
        hF = b.assume(b.eq(eqxy, H.F))
        n_eq = H.eqt_intro(H.eqf_elim(hF))
        lF = b.trans(H.ap_thm(H.ap_term(H.OR, n_eq), app(PA, xA)), H.prove_taut(b.eq(H.mk_or(H.T, app(PA, xA)), H.T), [app(PA, xA)]))
        rF = b.trans(H.ap_thm(H.ap_term(H.OR, n_eq), app(PA, yA)), H.prove_taut(b.eq(H.mk_or(H.T, app(PA, yA)), H.T), [app(PA, yA)]))
        return H.gens([PA, xA, yA], H.bool_cases(eqxy, cT, b.trans(lF, b.sym(rF))))

    b.export_thm(_prove_disj_eq_cong())

    # [122] SWAP_FORALL_THM: !R. (!x y. R x y) = (!y x. R x y)
    b.export_thm(H.gen(R_AB, H.prove_iff(
        H.mk_foralls([xA, yB], apps(R_AB, xA, yB)),
        H.mk_foralls([yB, xA], apps(R_AB, xA, yB)),
        lambda h: H.gens([yB, xA], H.specs([xA, yB], h)),
        lambda h: H.gens([xA, yB], H.specs([yB, xA], h)),
    )))

    # Also export the 13 BoolDefs axioms + ETA_AX + stdBaseExtra theorems so downstream
    # articles resolve them directly in both syntactic `LINK` and semantic `VLINK`!
    for th in [
        H.TRUTH, H.IMP_DEF, H.FORALL_DEF, H.AND_DEF, H.FUN_EQ_THM, H.EXISTS_DEF,
        H.F_EQ_NOT, H.NOT_EXISTS_THM, H.EQ_SYM_EQ, H.EQ_T_LEFT, H.SELECT_AX,
        H.BOOL_CASES_AX, H.OR_DEF,
    ]:
        b.export_thm(th)
    b.export_thm(H.gen(fAB, H.eta_conv(lam(xA, app(fAB, xA)))))
    # NOT_CLAUSES: (!x. ~~x = x) /\ (~T = F) /\ (~F = T)
    b.export_thm(H.conj(
        H.prove_forall_taut([t], b.eq(H.mk_not(H.mk_not(t)), t)),
        H.conj(H.NOT_T, H.NOT_F),
    ))
    # NOT_TF: ~(T = F) /\ ~(F = T)
    b.export_thm(H.prove_taut(H.mk_and(H.mk_not(b.eq(H.T, H.F)), H.mk_not(b.eq(H.F, H.T))), []))
    # F_DEF: F = !x:bool. x
    b.export_thm(H.prove_iff(
        H.F,
        H.mk_forall(t, t),
        lambda h: H.gen(t, H.contr(t, h)),
        lambda h: H.spec(H.F, h),
    ))
    # AND_T_LEFT (quantified & free var t)
    b.export_thm(H.prove_forall_taut([t], b.eq(H.mk_and(H.T, t), t)))
    b.export_thm(H.prove_taut(b.eq(H.mk_and(H.T, t), t), [t]))
    # NOT_AND_NOT (quantified & free var t)
    b.export_thm(H.prove_forall_taut([t], H.mk_not(H.mk_and(t, H.mk_not(t)))))
    b.export_thm(H.prove_taut(H.mk_not(H.mk_and(t, H.mk_not(t))), [t]))
    # FORALL_ETA_FV & EXISTS_ETA_FV (free var f : A -> bool)
    f_Ab = Var("f", arr(TV_A, BOOL))
    b.export_thm(H.ap_term(H.c_forall(TV_A), b.sym(H.eta_conv(lam(xA, app(f_Ab, xA))))))
    b.export_thm(H.ap_term(H.c_exists(TV_A), b.sym(H.eta_conv(lam(xA, app(f_Ab, xA))))))

    return b.render(), b.exports_count


def main() -> None:
    out_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
    min_txt, min_n = build_min_article()
    bool_txt, bool_n = build_bool_article()
    min_path = os.path.join(out_dir, "min.ot.art")
    bool_path = os.path.join(out_dir, "bool.ot.art")
    with open(min_path, "w") as f:
        f.write(min_txt)
    with open(bool_path, "w") as f:
        f.write(bool_txt)
    print(f"Wrote {min_path} ({min_txt.count(chr(10))} lines, {min_n} exports)")
    print(f"Wrote {bool_path} ({bool_txt.count(chr(10))} lines, {bool_n} exports)")


if __name__ == "__main__":
    main()
