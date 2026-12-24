-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ConvCert

/-!
# PanZk.ZkLean.ExprFast — what compiled code runs for equality and substitution of terms

The terms of a certificate search share most of their parts. Equality of two terms stops here at a pair that is one object, and lifting,
instantiation and abstraction return the parts they do not change as they are, so that the parts stay one object. Each is proved equal to the
definition of `PanZk.ZkLean.Syntax` that it replaces in compiled code (`csimp`), in the modules that import this one. The kernel unfolds the
definitions as before.
-/

namespace PanZk.ZkLean

set_option autoImplicit false

/-! ## Equality -/

/-- Decide `r`, which is `p ∧ q`, looking at `q` only when `p` holds. -/
@[inline] def decBoth {p q r : Prop} (h : r ↔ p ∧ q) (dp : Decidable p) (dq : Unit → Decidable q) :
    Decidable r :=
  match dp with
  | isFalse np => isFalse fun hr => np (h.1 hr).1
  | isTrue hp => match dq () with
    | isFalse nq => isFalse fun hr => nq (h.1 hr).2
    | isTrue hq => isTrue (h.2 ⟨hp, hq⟩)

/-- Equality of terms. Compiled code stops at a pair that is one object (`withPtrEq`), which in the
terms of a certificate search is most pairs of equal terms. -/
def decExpr (a b : Expr) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | .app f x, .app g y => decBoth (by simp) (decExpr f g) fun _ => decExpr x y
    | .lam f x, .lam g y => decBoth (by simp) (decExpr f g) fun _ => decExpr x y
    | .forallE f x, .forallE g y => decBoth (by simp) (decExpr f g) fun _ => decExpr x y
    | .letE A v x, .letE B w y => decBoth (q := v = w ∧ x = y) (by simp) (decExpr A B) fun _ =>
        decBoth .rfl (decExpr v w) fun _ => decExpr x y
    | .proj s i x, .proj t j y =>
      decBoth (p := s = t ∧ i = j) (by simp [and_assoc]) inferInstance fun _ => decExpr x y
    | a, b => inferInstanceAs (Decidable (a = b))

@[csimp] theorem instDecidableEqExpr_eq_decExpr : @instDecidableEqExpr = @decExpr := by
  funext a b; exact Subsingleton.elim _ _

@[csimp] theorem decEqExpr_eq_decExpr : @instDecidableEqExpr.decEq = @decExpr := by
  funext a b; exact Subsingleton.elim _ _

/-! ## Substitution

`none` says that the term stays as it is. -/

namespace Expr

/-- `mk a b` with the new parts, where one is new. -/
@[inline] def rebuilt (mk : Expr → Expr → Expr) (a b : Expr) : Option Expr → Option Expr → Option Expr
  | none, none => none
  | some a', none => some (mk a' b)
  | none, some b' => some (mk a b')
  | some a', some b' => some (mk a' b')

theorem rebuilt_getD (mk : Expr → Expr → Expr) (a b : Expr) (a' b' : Option Expr) :
    (rebuilt mk a b a' b').getD (mk a b) = mk (a'.getD a) (b'.getD b) := by
  cases a' <;> cases b' <;> rfl

@[inline] def rebuiltLet (ty v b : Expr) : Option Expr → Option Expr → Option Expr → Option Expr
  | none, none, none => none
  | ty', v', b' => some (.letE (ty'.getD ty) (v'.getD v) (b'.getD b))

theorem rebuiltLet_getD (ty v b : Expr) (ty' v' b' : Option Expr) :
    (rebuiltLet ty v b ty' v' b').getD (.letE ty v b) = .letE (ty'.getD ty) (v'.getD v) (b'.getD b) := by
  cases ty' <;> cases v' <;> cases b' <;> rfl

theorem map_proj_getD (s i : Nat) (e : Expr) (e' : Option Expr) :
    (e'.map (Expr.proj s i)).getD (.proj s i e) = .proj s i (e'.getD e) := by
  cases e' <;> rfl

def lifted (c d : Nat) : Expr → Option Expr
  | .bvar i => if i < c then none else some (.bvar (i + d))
  | .fvar _ | .sort _ | .const _ _ | .lit _ => none
  | .app f a => rebuilt .app f a (lifted c d f) (lifted c d a)
  | .lam ty b => rebuilt .lam ty b (lifted c d ty) (lifted (c + 1) d b)
  | .forallE ty b => rebuilt .forallE ty b (lifted c d ty) (lifted (c + 1) d b)
  | .letE ty v b => rebuiltLet ty v b (lifted c d ty) (lifted c d v) (lifted (c + 1) d b)
  | .proj s i e => (lifted c d e).map (.proj s i)

theorem lifted_getD (d : Nat) (e : Expr) : ∀ c, (lifted c d e).getD e = liftLoose c d e := by
  induction e with
  | bvar i => intro c; simp only [lifted, liftLoose]; split <;> rfl
  | fvar | sort | const | lit => intro c; rfl
  | app f a hf ha => intro c; simp only [lifted, liftLoose, rebuilt_getD, hf, ha]
  | lam t b ht hb => intro c; simp only [lifted, liftLoose, rebuilt_getD, ht, hb]
  | forallE t b ht hb => intro c; simp only [lifted, liftLoose, rebuilt_getD, ht, hb]
  | letE t v b ht hv hb => intro c; simp only [lifted, liftLoose, rebuiltLet_getD, ht, hv, hb]
  | proj s i e he => intro c; simp only [lifted, liftLoose, map_proj_getD, he]

theorem liftLoose_zero (e : Expr) : ∀ c, liftLoose c 0 e = e := by
  induction e with
  | bvar i => intro c; simp only [liftLoose, Nat.add_zero, ite_self]
  | fvar | sort | const | lit => intro c; rfl
  | app f a hf ha => intro c; simp only [liftLoose, hf, ha]
  | lam t b ht hb => intro c; simp only [liftLoose, ht, hb]
  | forallE t b ht hb => intro c; simp only [liftLoose, ht, hb]
  | letE t v b ht hv hb => intro c; simp only [liftLoose, ht, hv, hb]
  | proj s i e he => intro c; simp only [liftLoose, he]

def liftFast (c d : Nat) (e : Expr) : Expr := if d = 0 then e else (lifted c d e).getD e

@[csimp] theorem liftLoose_eq_fast : @liftLoose = @liftFast := by
  funext c d e
  unfold liftFast
  split
  · next h => rw [h, liftLoose_zero]
  · rw [lifted_getD]

def instantiated (c : Nat) (v : Expr) : Expr → Option Expr
  | .bvar i => if i < c then none else if i = c then some (liftFast 0 c v) else some (.bvar (i - 1))
  | .fvar _ | .sort _ | .const _ _ | .lit _ => none
  | .app f a => rebuilt .app f a (instantiated c v f) (instantiated c v a)
  | .lam ty b => rebuilt .lam ty b (instantiated c v ty) (instantiated (c + 1) v b)
  | .forallE ty b => rebuilt .forallE ty b (instantiated c v ty) (instantiated (c + 1) v b)
  | .letE ty v' b => rebuiltLet ty v' b (instantiated c v ty) (instantiated c v v') (instantiated (c + 1) v b)
  | .proj s i e => (instantiated c v e).map (.proj s i)

theorem instantiated_getD (v e : Expr) : ∀ c, (instantiated c v e).getD e = instAt c v e := by
  induction e with
  | bvar i =>
    intro c
    simp only [instantiated, instAt, liftLoose_eq_fast]
    split
    · rfl
    · split <;> rfl
  | fvar | sort | const | lit => intro c; rfl
  | app f a hf ha => intro c; simp only [instantiated, instAt, rebuilt_getD, hf, ha]
  | lam t b ht hb => intro c; simp only [instantiated, instAt, rebuilt_getD, ht, hb]
  | forallE t b ht hb => intro c; simp only [instantiated, instAt, rebuilt_getD, ht, hb]
  | letE t w b ht hw hb => intro c; simp only [instantiated, instAt, rebuiltLet_getD, ht, hw, hb]
  | proj s i e he => intro c; simp only [instantiated, instAt, map_proj_getD, he]

def instFast (c : Nat) (v e : Expr) : Expr := (instantiated c v e).getD e

@[csimp] theorem instAt_eq_fast : @instAt = @instFast := by
  funext c v e; exact (instantiated_getD v e c).symm

def abstracted (x c : Nat) : Expr → Option Expr
  | .fvar y => if y = x then some (.bvar c) else none
  | .bvar _ | .sort _ | .const _ _ | .lit _ => none
  | .app f a => rebuilt .app f a (abstracted x c f) (abstracted x c a)
  | .lam ty b => rebuilt .lam ty b (abstracted x c ty) (abstracted x (c + 1) b)
  | .forallE ty b => rebuilt .forallE ty b (abstracted x c ty) (abstracted x (c + 1) b)
  | .letE ty v b => rebuiltLet ty v b (abstracted x c ty) (abstracted x c v) (abstracted x (c + 1) b)
  | .proj s i e => (abstracted x c e).map (.proj s i)

theorem abstracted_getD (x : Nat) (e : Expr) : ∀ c, (abstracted x c e).getD e = abstractAt x c e := by
  induction e with
  | fvar y => intro c; simp only [abstracted, abstractAt]; split <;> rfl
  | bvar | sort | const | lit => intro c; rfl
  | app f a hf ha => intro c; simp only [abstracted, abstractAt, rebuilt_getD, hf, ha]
  | lam t b ht hb => intro c; simp only [abstracted, abstractAt, rebuilt_getD, ht, hb]
  | forallE t b ht hb => intro c; simp only [abstracted, abstractAt, rebuilt_getD, ht, hb]
  | letE t v b ht hv hb => intro c; simp only [abstracted, abstractAt, rebuiltLet_getD, ht, hv, hb]
  | proj s i e he => intro c; simp only [abstracted, abstractAt, map_proj_getD, he]

def abstractFast (x c : Nat) (e : Expr) : Expr := (abstracted x c e).getD e

@[csimp] theorem abstractAt_eq_fast : @abstractAt = @abstractFast := by
  funext x c e; exact (abstracted_getD x e c).symm

end Expr

end PanZk.ZkLean
