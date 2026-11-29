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

section Intro

variable {axs : List (List Term × Term)} {H : Term → Prop}

theorem closeFv_tmT (k : Nat) (c : OTName) (α : HolType) : closeFv k c α tmT = tmT := by
  simp [tmT, semEqTerm, idBool', mkAbsT, closeFv]

theorem idZero_tmT : IdZero tmT := by
  simp [tmT, semEqTerm, idBool', mkAbsT, IdZero]

/-- ∀-introduction: what holds of a fresh variable holds of every value. -/
theorem proves_forall_intro {α : HolType} {body : Term} (wb : Wt [α] body bTy) (hz : IdZero body)
    (c : OTName) (hfresh : ∀ h, H h → fvFree c α h) (hfb : fvFree c α body)
    (h : Proves axs H (termSubst 0 (.mk 0 (.fvar c α)) body)) :
    Proves axs H (forallE α body) := by
  obtain ⟨hs, hh, d⟩ := proves_toEqT h
  have dabs := Deriv.absThm hs _ _ bTy c α d (fun x hx => hfresh x (hh x hx))
  have e₁ : closeFv 0 c α (termSubst 0 (.mk 0 (.fvar c α)) body) = body :=
    close_open c α wb [] rfl hfb hz
  rw [e₁, closeFv_tmT] at dabs
  exact proves_eqMp (proves_sym (proves_forall_iff wb)) ⟨hs, hh, dabs⟩

end Intro

/-!
## Conjunction and implication
-/

/-- The type of a curried binary boolean function. -/
def bin2 : HolType := arrowAt 0 bTy (arrowAt 0 bTy bTy)

/-- `f p q`, with `f` the outermost index. -/
def apply2 (p q : Term) : Term :=
  mkAppT (mkAppT (.mk 0 (.bvar 0 bin2)) p (arrowAt 0 bTy bTy)) q bTy

/-- `p ∧ q` is `(λf. f p q) = (λf. f T T)`. -/
def andT (p q : Term) : Term :=
  semEqTerm (mkAbsT bin2 (apply2 p q) bTy) (mkAbsT bin2 (apply2 tmT tmT) bTy) (arrowAt 0 bin2 bTy)

/-- `p ⇒ q` is `(p ∧ q) = p`. -/
def impT (p q : Term) : Term := semEqTerm (andT p q) p bTy

def wtApply2 {Γ : List HolType} {p q : Term} (wp : Wt (bin2 :: Γ) p bTy)
    (wq : Wt (bin2 :: Γ) q bTy) : Wt (bin2 :: Γ) (apply2 p q) bTy :=
  Wt.app _ _ q bTy bTy 0 0
    (Wt.app _ _ p bTy (arrowAt 0 bTy bTy) 0 0 (Wt.bvar (bin2 :: Γ) 0 bin2 0 rfl) wp) wq

def wtAndT {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy) : Wt [] (andT p q) bTy :=
  wtSemEq (Wt.abs [] _ bin2 bTy 0 0 (wtApply2 (weakenR [bin2] (Γ := []) wp |> fun w => w)
      (weakenR [bin2] (Γ := []) wq)))
    (Wt.abs [] _ bin2 bTy 0 0 (wtApply2 (wtT [bin2]) (wtT [bin2])))

def wtImpT {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy) : Wt [] (impT p q) bTy :=
  wtSemEq (wtAndT wp wq) wp

section AndImp

variable {axs : List (List Term × Term)} {H : Term → Prop}

/-- Congruence through a context with one hole, the outermost index. -/
theorem proves_congr {α β : HolType} {C a b : Term} (wC : Wt [α] C β) (wa : Wt [] a α)
    (wb : Wt [] b α) (h : Proves axs H (semEqTerm a b α)) :
    Proves axs H (semEqTerm (termSubst 0 a C) (termSubst 0 b C) β) := by
  have h₁ := proves_app (proves_refl (axs := axs) (H := H) (Wt.abs [] C α β 0 0 wC)) h
  exact proves_trans (proves_trans (proves_sym (proves_beta wC wa)) h₁) (proves_beta wC wb)

/-- `λx y. x`. -/
def kFst : Term := mkAbsT bTy (mkAbsT bTy (.mk 0 (.bvar 1 bTy)) bTy) (arrowAt 0 bTy bTy)

/-- `λx y. y`. -/
def kSnd : Term := mkAbsT bTy (mkAbsT bTy (.mk 0 (.bvar 0 bTy)) bTy) (arrowAt 0 bTy bTy)

def wtKFst : Wt [] kFst bin2 :=
  Wt.abs [] _ bTy (arrowAt 0 bTy bTy) 0 0
    (Wt.abs [bTy] _ bTy bTy 0 0 (Wt.bvar [bTy, bTy] 1 bTy 0 rfl))

def wtKSnd : Wt [] kSnd bin2 :=
  Wt.abs [] _ bTy (arrowAt 0 bTy bTy) 0 0
    (Wt.abs [bTy] _ bTy bTy 0 0 (Wt.bvar [bTy, bTy] 0 bTy 0 rfl))

/-- `(λf. f p q) K` reduces to `K p q`, and that to `p` or `q`. -/
theorem proves_sel {p q K res : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy) (wK : Wt [] K bin2)
    (hK : Proves axs H (semEqTerm (mkAppT (mkAppT K p (arrowAt 0 bTy bTy)) q bTy) res bTy)) :
    Proves axs H (semEqTerm (mkAppT (mkAbsT bin2 (apply2 p q) bTy) K bTy) res bTy) := by
  have hb := proves_beta (axs := axs) (H := H)
    (wtApply2 (weakenR [bin2] (Γ := []) wp) (weakenR [bin2] (Γ := []) wq)) wK
  have hs : termSubst 0 K (apply2 p q) = mkAppT (mkAppT K p (arrowAt 0 bTy bTy)) q bTy := by
    simp [apply2, mkAppT, termSubst, termSubst_closed _ p 0 (wt_lc wp),
      termSubst_closed _ q 0 (wt_lc wq)]
  rw [hs] at hb
  exact proves_trans hb hK

theorem proves_kFst {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy) :
    Proves axs H (semEqTerm (mkAppT (mkAppT kFst p (arrowAt 0 bTy bTy)) q bTy) p bTy) := by
  have w1 : Wt [bTy] (mkAbsT bTy (.mk 0 (.bvar 1 bTy)) bTy) (arrowAt 0 bTy bTy) :=
    Wt.abs [bTy] _ bTy bTy 0 0 (Wt.bvar [bTy, bTy] 1 bTy 0 rfl)
  have hb₁ := proves_beta (axs := axs) (H := H) w1 wp
  have hs₁ : termSubst 0 p (mkAbsT bTy (.mk 0 (.bvar 1 bTy)) bTy) = mkAbsT bTy p bTy := by
    simp [mkAbsT, termSubst]
  rw [hs₁] at hb₁
  have h₂ := proves_app hb₁ (proves_refl (axs := axs) (H := H) wq)
  have hb₂ := proves_beta (axs := axs) (H := H) (weakenR [bTy] (Γ := []) wp) wq
  rw [termSubst_closed _ p 0 (wt_lc wp)] at hb₂
  exact proves_trans h₂ hb₂

theorem proves_kSnd {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy) :
    Proves axs H (semEqTerm (mkAppT (mkAppT kSnd p (arrowAt 0 bTy bTy)) q bTy) q bTy) := by
  have w1 : Wt [bTy] (mkAbsT bTy (.mk 0 (.bvar 0 bTy)) bTy) (arrowAt 0 bTy bTy) :=
    Wt.abs [bTy] _ bTy bTy 0 0 (Wt.bvar [bTy, bTy] 0 bTy 0 rfl)
  have hb₁ := proves_beta (axs := axs) (H := H) w1 wp
  have hs₁ : termSubst 0 p (mkAbsT bTy (.mk 0 (.bvar 0 bTy)) bTy) =
      mkAbsT bTy (.mk 0 (.bvar 0 bTy)) bTy := by
    simp [mkAbsT, termSubst]
  rw [hs₁] at hb₁
  have h₂ := proves_app hb₁ (proves_refl (axs := axs) (H := H) wq)
  have hb₂ := proves_beta (axs := axs) (H := H) (Wt.bvar [bTy] 0 bTy 0 rfl) wq
  simp only [termSubst, if_true] at hb₂
  exact proves_trans h₂ hb₂

theorem proves_and_intro {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy)
    (hp : Proves axs H p) (hq : Proves axs H q) : Proves axs H (andT p q) := by
  have wC₁ : Wt [bTy] (mkAbsT bin2 (apply2 (.mk 0 (.bvar 1 bTy)) q) bTy) (arrowAt 0 bin2 bTy) :=
    Wt.abs [bTy] _ bin2 bTy 0 0
      (wtApply2 (Wt.bvar [bin2, bTy] 1 bTy 0 rfl) (weakenR [bin2, bTy] (Γ := []) wq))
  have h₁ := proves_congr wC₁ wp (wtT []) (proves_toEqT hp)
  have wC₂ : Wt [bTy] (mkAbsT bin2 (apply2 tmT (.mk 0 (.bvar 1 bTy))) bTy) (arrowAt 0 bin2 bTy) :=
    Wt.abs [bTy] _ bin2 bTy 0 0 (wtApply2 (wtT [bin2, bTy]) (Wt.bvar [bin2, bTy] 1 bTy 0 rfl))
  have h₂ := proves_congr wC₂ wq (wtT []) (proves_toEqT hq)
  have e₁ : termSubst 0 p (mkAbsT bin2 (apply2 (.mk 0 (.bvar 1 bTy)) q) bTy) =
      mkAbsT bin2 (apply2 p q) bTy := by
    simp [mkAbsT, apply2, mkAppT, termSubst, termSubst_closed _ q 1 (lcAt_mono q (Nat.zero_le _) (wt_lc wq))]
  have e₂ : termSubst 0 tmT (mkAbsT bin2 (apply2 (.mk 0 (.bvar 1 bTy)) q) bTy) =
      mkAbsT bin2 (apply2 tmT q) bTy := by
    simp [mkAbsT, apply2, mkAppT, termSubst, termSubst_closed _ q 1 (lcAt_mono q (Nat.zero_le _) (wt_lc wq))]
  have e₃ : termSubst 0 q (mkAbsT bin2 (apply2 tmT (.mk 0 (.bvar 1 bTy))) bTy) =
      mkAbsT bin2 (apply2 tmT q) bTy := by
    simp [mkAbsT, apply2, mkAppT, termSubst, termSubst_tmT]
  have e₄ : termSubst 0 tmT (mkAbsT bin2 (apply2 tmT (.mk 0 (.bvar 1 bTy))) bTy) =
      mkAbsT bin2 (apply2 tmT tmT) bTy := by
    simp [mkAbsT, apply2, mkAppT, termSubst, termSubst_tmT]
  rw [e₁, e₂] at h₁
  rw [e₃, e₄] at h₂
  exact proves_trans h₁ h₂

theorem proves_and_elim₁ {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy)
    (h : Proves axs H (andT p q)) : Proves axs H p := by
  have h₁ := proves_app h (proves_refl (axs := axs) (H := H) wtKFst)
  have l := proves_sel (axs := axs) (H := H) wp wq wtKFst (proves_kFst wp wq)
  have r := proves_sel (axs := axs) (H := H) (wtT []) (wtT []) wtKFst (proves_kFst (wtT []) (wtT []))
  exact proves_eqT (proves_trans (proves_trans (proves_sym l) h₁) r)

theorem proves_and_elim₂ {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy)
    (h : Proves axs H (andT p q)) : Proves axs H q := by
  have h₁ := proves_app h (proves_refl (axs := axs) (H := H) wtKSnd)
  have l := proves_sel (axs := axs) (H := H) wp wq wtKSnd (proves_kSnd wp wq)
  have r := proves_sel (axs := axs) (H := H) (wtT []) (wtT []) wtKSnd (proves_kSnd (wtT []) (wtT []))
  exact proves_eqT (proves_trans (proves_trans (proves_sym l) h₁) r)

/-- ⇒-introduction. -/
theorem proves_imp_intro {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy)
    (h : Proves axs (fun x => H x ∨ x = p) q) : Proves axs H (impT p q) :=
  proves_deduct (proves_and_intro wp wq (proves_assume ⟨wp⟩ (Or.inr rfl)) h)
    (proves_and_elim₁ wp wq (proves_assume ⟨wtAndT wp wq⟩ (Or.inr rfl)))

/-- Modus ponens. -/
theorem proves_imp_elim {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy)
    (h : Proves axs H (impT p q)) (hp : Proves axs H p) : Proves axs H q :=
  proves_and_elim₂ wp wq (proves_eqMp (proves_sym h) hp)

end AndImp

end PanZk.HolMeta
