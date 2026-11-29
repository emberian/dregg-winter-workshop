import PanZk.HolMeta.Complete

/-!
HOL's connectives, as terms, and their rules.

The ten rules have no connectives. HOL defines them as λ-terms:
`∀ = λP. P = (λx. T)`, and the others from it. Here they are terms, not
constants, so no definition is needed, and their introduction and
elimination rules are derived from the ten rules at the level of `Proves`.
With them, Diaconescu's argument derives excluded middle, and so double
negation elimination, from Hilbert choice.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

section Rules

variable {axs : List (List Term × Term)} {H : Term → Prop}

theorem proves_of_deriv {hs : List Term} {c : Term} (h : ∀ x, x ∈ hs → H x)
    (d : Deriv axs hs c) : Proves axs H c := ⟨hs, h, d⟩

/-- `betaConv` as a theorem about sets. -/
theorem proves_beta {bty cod : HolType} {body arg : Term} (wb : Wt [bty] body cod)
    (wa : Wt [] arg bty) :
    Proves axs H (semEqTerm (mkAppT (mkAbsT bty body cod) arg cod) (termSubst 0 arg body) cod) :=
  proves_of_deriv (fun _ h => by cases h) (Deriv.beta bty body cod arg ⟨wb⟩ ⟨wa⟩)

/-- From an equation of booleans and its left side, its right side. -/
theorem proves_eqT {t : Term} (h : Proves axs H (semEqTerm t tmT bTy)) : Proves axs H t :=
  proves_eqMp (proves_sym h) proves_T

/-- A boolean is true exactly when it equals `T`. -/
theorem proves_toEqT {t : Term} (h : Proves axs H t) :
    Proves axs H (semEqTerm t tmT bTy) :=
  proves_deduct (h.mono fun _ hx => Or.inl hx) (proves_T.mono fun _ hx => Or.inl hx)

end Rules

/-!
## Universal quantification
-/

def predTy (α : HolType) : HolType := arrowAt 0 α bTy

/-- `λx:α. T`. -/
def constTα (α : HolType) : Term := mkAbsT α tmT bTy

/-- `∀ = λP. P = (λx. T)`. -/
def allT (α : HolType) : Term :=
  mkAbsT (predTy α) (semEqTerm (.mk 0 (.bvar 0 (predTy α))) (constTα α) (predTy α)) bTy

/-- `∀x:α. body`, with `x` the outermost index of `body`. -/
def forallE (α : HolType) (body : Term) : Term :=
  mkAppT (allT α) (mkAbsT α body bTy) bTy

def wtConstTα (Γ : List HolType) (α : HolType) : Wt Γ (constTα α) (predTy α) :=
  Wt.abs Γ _ α bTy 0 0 (wtT (α :: Γ))

def wtAllT (Γ : List HolType) (α : HolType) : Wt Γ (allT α) (arrowAt 0 (predTy α) bTy) :=
  Wt.abs Γ _ (predTy α) bTy 0 0
    (wtSemEq (Wt.bvar (predTy α :: Γ) 0 (predTy α) 0 rfl) (wtConstTα (predTy α :: Γ) α))

def wtForallE {Γ : List HolType} {α : HolType} {body : Term} (wb : Wt (α :: Γ) body bTy) :
    Wt Γ (forallE α body) bTy :=
  Wt.app Γ _ _ (predTy α) bTy 0 0 (wtAllT Γ α) (Wt.abs Γ body α bTy 0 0 wb)

theorem lcAt_tmT (k : Nat) : lcAt k tmT = true := by
  simp [tmT, semEqTerm, idBool', mkAbsT, lcAt]

theorem termSubst_tmT (k : Nat) (a : Term) : termSubst k a tmT = tmT := by
  simp [tmT, semEqTerm, idBool', mkAbsT, termSubst]

theorem termSubst_constTα (k : Nat) (a : Term) (α : HolType) :
    termSubst k a (constTα α) = constTα α := by
  simp [constTα, mkAbsT, termSubst, termSubst_tmT]

section Forall

variable {axs : List (List Term × Term)} {H : Term → Prop}

/-- `∀x. body` is `(λx. body) = (λx. T)`. -/
theorem proves_forall_iff {α : HolType} {body : Term} (wb : Wt [α] body bTy) :
    Proves axs H (semEqTerm (forallE α body)
      (semEqTerm (mkAbsT α body bTy) (constTα α) (predTy α)) bTy) := by
  have h := proves_beta (axs := axs) (H := H)
    (Wt.bvar [predTy α] 0 (predTy α) 0 rfl |> fun w => wtSemEq w (wtConstTα [predTy α] α))
    (Wt.abs [] body α bTy 0 0 wb)
  simpa [forallE, allT, semEqTerm, termSubst, termSubst_constTα, bTy, predTy, mkAppT, mkAbsT]
    using h

/-- ∀-elimination. -/
theorem proves_forall_elim {α : HolType} {body a : Term} (wb : Wt [α] body bTy)
    (wa : Wt [] a α) (h : Proves axs H (forallE α body)) :
    Proves axs H (termSubst 0 a body) := by
  have h₁ : Proves axs H (semEqTerm (mkAbsT α body bTy) (constTα α) (predTy α)) :=
    proves_eqMp (proves_forall_iff wb) h
  have h₂ := proves_app h₁ (proves_refl (axs := axs) (H := H) wa)
  have hb₁ := proves_beta (axs := axs) (H := H) wb wa
  have hb₂ := proves_beta (axs := axs) (H := H) (wtT [α]) wa
  rw [termSubst_tmT] at hb₂
  exact proves_eqT (proves_trans (proves_trans (proves_sym hb₁) h₂) hb₂)

end Forall

end PanZk.HolMeta
