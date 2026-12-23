-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelSorts

/-!
# PanZk.ZkLean.KernelLow — the kernel's judgments with `Prop`, `Type` and `Type 1` the only sorts that are typed

`LowEq T Γ a b A` and `LowTyped T Γ e A` are `DefEq` and `HasType` derived with `Sort u : Sort (u + 1)` for levels `u` below three alone
(`EqIn LowSort`). `Type 2` is still a type, that of `Type 1`; it has none itself. The rules have the names they have there. This is
what the `.zolean` book derives (`PanZk.ZkLean.ZkLeanWholeBook`), and what the set model with three universes of `KernelSets` makes true.
-/

namespace PanZk.ZkLean

set_option autoImplicit false

/-- A level below three, its parameters read as `0`. -/
def LowSort (u : Level) : Prop := u.eval (fun _ => 0) < 3

def LowEq (T : TCtx) (Γ : LCtx) (a b A : Expr) : Prop := EqIn LowSort T Γ a b A
def LowTyped (T : TCtx) (Γ : LCtx) (e A : Expr) : Prop := EqIn LowSort T Γ e e A

variable {T : TCtx} {Γ : LCtx}

namespace LowEq

theorem refl {e A : Expr} (h : LowTyped T Γ e A) : LowEq T Γ e e A := h
theorem symm {a b A : Expr} (h : LowEq T Γ a b A) : LowEq T Γ b a A := EqIn.symm h
theorem trans {a b c A : Expr} (h : LowEq T Γ a b A) (h' : LowEq T Γ b c A) : LowEq T Γ a c A := EqIn.trans h h'
theorem convType {a b A B : Expr} {u : Level} (h : LowEq T Γ a b A) (h' : LowEq T Γ A B (.sort u)) : LowEq T Γ a b B := EqIn.convType h h'
theorem beta {A b a B : Expr} (h : LowTyped T Γ (.lam A b) (.forallE A B)) (h' : LowTyped T Γ a A) :
    LowEq T Γ (.app (.lam A b) a) (Expr.inst1 b a) (Expr.inst1 B a) := EqIn.beta h h'
theorem delta {c : Nat} {us : List Level} {lps : List Nat} {v A : Expr} (h1 : T.env.defnVal? c = some (lps, v)) (h2 : us.length = lps.length)
    (h : LowTyped T Γ (.const c us) A) : LowEq T Γ (.const c us) (v.instLevels lps us) A := EqIn.delta h1 h2 h
theorem zetaLet {ty v b A : Expr} (h : LowTyped T Γ (.letE ty v b) A) : LowEq T Γ (.letE ty v b) (Expr.inst1 b v) A := EqIn.zetaLet h
theorem zetaFVar {x : Nat} {ty v : Expr} (h : Γ.find? x = some (.ldecl x ty v)) : LowEq T Γ (.fvar x) v ty := EqIn.zetaFVar h
theorem iota {r : Nat} {us : List Level} {lps : List Nat} {ri : RecInfo} {pre : List Expr} {k : Nat} {cus : List Level} {cargs extra : List Expr}
    {rule : RecRule} {A : Expr} (h1 : T.env.recInfo? r = some (lps, ri)) (h2 : List.find? (fun rr => rr.ctor == k) ri.rules = some rule)
    (h3 : us.length = lps.length) (h4 : pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices) (h5 : cargs.length = ri.nparams + rule.nfields)
    (h : LowTyped T Γ (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra)) A) :
    LowEq T Γ (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra))
      (Expr.mkApps (rule.rhs.instLevels lps us) (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams ++ extra)) A :=
  EqIn.iota h1 h2 h3 h4 h5 h
theorem natLitSucc {n nat z sc : Nat} {A : Expr} (h1 : T.env.natIds = some (nat, z, sc)) (h : LowTyped T Γ (.lit (.natVal (n + 1))) A) :
    LowEq T Γ (.lit (.natVal (n + 1))) (.app (.const sc []) (.lit (.natVal n))) A := EqIn.natLitSucc h1 h
theorem natLitZero {nat z sc : Nat} {A : Expr} (h1 : T.env.natIds = some (nat, z, sc)) (h : LowTyped T Γ (.lit (.natVal 0)) A) :
    LowEq T Γ (.lit (.natVal 0)) (.const z []) A := EqIn.natLitZero h1 h
theorem sortEq {u v : Level} {A : Expr} (h1 : Level.equiv u v = true) (h2 : v.paramsIn T.lps = true) (h : LowTyped T Γ (.sort u) A) :
    LowEq T Γ (.sort u) (.sort v) A := EqIn.sortEq h1 h2 h
theorem constLevels {c : Nat} {us vs : List Level} {A : Expr} (h1 : Level.equivList us vs = true) (h2 : vs.all (Level.paramsIn T.lps) = true)
    (h : LowTyped T Γ (.const c us) A) : LowEq T Γ (.const c us) (.const c vs) A := EqIn.constLevels h1 h2 h
theorem congApp {f f' a a' A B : Expr} (h : LowEq T Γ f f' (.forallE A B)) (h' : LowEq T Γ a a' A) :
    LowEq T Γ (.app f a) (.app f' a') (Expr.inst1 B a) := EqIn.app h h'
theorem congLam {x : Nat} {A A' b b' B : Expr} {u : Level} (hx : Γ.fresh x = true) (h : LowEq T Γ A A' (.sort u))
    (h' : LowEq T (.cdecl x A :: Γ) b b' B) :
    LowEq T Γ (.lam A (Expr.abstractAt x 0 b)) (.lam A' (Expr.abstractAt x 0 b')) (.forallE A (Expr.abstractAt x 0 B)) := EqIn.lam hx h h'
theorem congForall {x : Nat} {A A' b b' : Expr} {u v : Level} (hx : Γ.fresh x = true) (h : LowEq T Γ A A' (.sort u))
    (h' : LowEq T (.cdecl x A :: Γ) b b' (.sort v)) :
    LowEq T Γ (.forallE A (Expr.abstractAt x 0 b)) (.forallE A' (Expr.abstractAt x 0 b')) (.sort (.imax u v)) := EqIn.forallE hx h h'
theorem etaLam {f A B : Expr} (h : LowTyped T Γ f (.forallE A B)) :
    LowEq T Γ (.lam A (.app (Expr.liftLoose 0 1 f) (.bvar 0))) f (.forallE A B) := EqIn.etaLam h
theorem proofIrrel {p q P : Expr} (h : LowTyped T Γ P (.sort .zero)) (h1 : LowTyped T Γ p P) (h2 : LowTyped T Γ q P) : LowEq T Γ p q P :=
  EqIn.proofIrrel h h1 h2

theorem left {a b A : Expr} (h : LowEq T Γ a b A) : LowTyped T Γ a A := EqIn.left h
theorem right {a b A : Expr} (h : LowEq T Γ a b A) : LowTyped T Γ b A := EqIn.right h
theorem defEq {a b A : Expr} (h : LowEq T Γ a b A) : DefEq T Γ a b A := EqIn.defEq h

/-- `β` from the premises of `lam` and `app`. -/
theorem betaOpen {x : Nat} {A b a B : Expr} {u : Level} (hx : Γ.fresh x = true) (hA : LowTyped T Γ A (.sort u))
    (hb : LowTyped T (.cdecl x A :: Γ) b B) (ha : LowTyped T Γ a A) :
    LowEq T Γ (.app (.lam A (Expr.abstractAt x 0 b)) a) (Expr.inst1 (Expr.abstractAt x 0 b) a) (Expr.inst1 (Expr.abstractAt x 0 B) a) :=
  .beta (EqIn.lam hx hA hb) ha

end LowEq

namespace LowTyped

theorem fvar {x : Nat} {d : LDecl} (h : Γ.find? x = some d) : LowTyped T Γ (.fvar x) d.ty := EqIn.fvar h
theorem sort {u : Level} (hl : LowSort u) (h : u.paramsIn T.lps = true) : LowTyped T Γ (.sort u) (.sort (.succ u)) := EqIn.sort hl h
theorem const {c : Nat} {us : List Level} {ci : ConstInfo} (h1 : T.env.find? c = some ci) (h2 : us.length = ci.lparams.length)
    (h3 : us.all (Level.paramsIn T.lps) = true) : LowTyped T Γ (.const c us) (ci.type.instLevels ci.lparams us) := EqIn.const h1 h2 h3
theorem app {f a A B : Expr} (h : LowTyped T Γ f (.forallE A B)) (h' : LowTyped T Γ a A) : LowTyped T Γ (.app f a) (Expr.inst1 B a) := EqIn.app h h'
theorem lam {x : Nat} {A b B : Expr} {u : Level} (hx : Γ.fresh x = true) (h : LowTyped T Γ A (.sort u)) (h' : LowTyped T (.cdecl x A :: Γ) b B) :
    LowTyped T Γ (.lam A (Expr.abstractAt x 0 b)) (.forallE A (Expr.abstractAt x 0 B)) := EqIn.lam hx h h'
theorem forallE {x : Nat} {A B : Expr} {u v : Level} (hx : Γ.fresh x = true) (h : LowTyped T Γ A (.sort u))
    (h' : LowTyped T (.cdecl x A :: Γ) B (.sort v)) : LowTyped T Γ (.forallE A (Expr.abstractAt x 0 B)) (.sort (.imax u v)) := EqIn.forallE hx h h'
theorem letE {x : Nat} {A v b B : Expr} {u : Level} (hx : Γ.fresh x = true) (h : LowTyped T Γ A (.sort u)) (h' : LowTyped T Γ v A)
    (h'' : LowTyped T (.ldecl x A v :: Γ) b B) :
    LowTyped T Γ (.letE A v (Expr.abstractAt x 0 b)) (Expr.inst1 (Expr.abstractAt x 0 B) v) := EqIn.letE hx h h' h''
theorem lit {n nat z sc : Nat} (h : T.env.natIds = some (nat, z, sc)) : LowTyped T Γ (.lit (.natVal n)) (.const nat []) := EqIn.lit h
theorem conv {e A B : Expr} {u : Level} (h : LowTyped T Γ e A) (h' : LowEq T Γ A B (.sort u)) : LowTyped T Γ e B := EqIn.convType h h'
theorem ofDefEq {a b A : Expr} (h : LowEq T Γ a b A) : LowTyped T Γ b A := EqIn.right h
theorem hasType {e A : Expr} (h : LowTyped T Γ e A) : HasType T Γ e A := EqIn.hasType h

end LowTyped

end PanZk.ZkLean
