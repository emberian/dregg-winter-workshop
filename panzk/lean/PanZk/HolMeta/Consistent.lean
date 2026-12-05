import PanZk.HolMeta.Deriv
import PanZk.HolMeta.Maximal

/-!
Consistency and maximal consistent sets.

`Proves axs H c` is derivability of `c` from finitely many members of the
set `H`. Truth and falsity are the usual equations between abstractions,
and falsity proves every boolean term. A set is consistent when it does not
prove falsity. Consistency has finite character, so every consistent set
extends to a maximal one (`lindenbaum`), and a maximal consistent set is
deductively closed and decides every boolean term.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

def Proves (axs : List (List Term × Term)) (H : Term → Prop) (c : Term) : Prop :=
  ∃ hs, (∀ h, h ∈ hs → H h) ∧ Deriv axs hs c

section Proves

variable {axs : List (List Term × Term)} {H : Term → Prop}

theorem Proves.mono {H' : Term → Prop} {c : Term} (h : Proves axs H c)
    (hsub : ∀ x, H x → H' x) : Proves axs H' c := by
  obtain ⟨hs, hh, d⟩ := h
  exact ⟨hs, fun x hx => hsub x (hh x hx), d⟩

theorem Proves.isBool {c : Term} (h : Proves axs H c) : IsBool c := by
  obtain ⟨_, _, d⟩ := h
  exact (deriv_wt d).1

theorem proves_refl {t : Term} {α : HolType} (w : Wt [] t α) :
    Proves axs H (semEqTerm t t α) :=
  ⟨[], fun _ h => (by cases h), Deriv.refl t α ⟨w⟩⟩

theorem proves_assume {t : Term} (w : IsBool t) (ht : H t) : Proves axs H t :=
  ⟨[t], fun x hx => (by
    simp only [List.mem_singleton] at hx
    exact hx ▸ ht), Deriv.assume t w⟩

theorem proves_eqMp {l r : Term} (h₁ : Proves axs H (semEqTerm l r (boolAt 0)))
    (h₂ : Proves axs H l) : Proves axs H r := by
  obtain ⟨hs₁, hh₁, d₁⟩ := h₁
  obtain ⟨hs₂, hh₂, d₂⟩ := h₂
  refine ⟨hs₁ ++ hs₂, ?_, Deriv.eqMp _ _ _ _ d₁ d₂⟩
  intro x hx
  cases List.mem_append.mp hx with
  | inl h => exact hh₁ x h
  | inr h => exact hh₂ x h

theorem proves_app {f g x y : Term} {a b : HolType}
    (h₁ : Proves axs H (semEqTerm f g (arrowAt 0 a b)))
    (h₂ : Proves axs H (semEqTerm x y a)) :
    Proves axs H (semEqTerm (mkAppT f x b) (mkAppT g y b) b) := by
  obtain ⟨hs₁, hh₁, d₁⟩ := h₁
  obtain ⟨hs₂, hh₂, d₂⟩ := h₂
  refine ⟨hs₁ ++ hs₂, ?_, Deriv.appThm _ _ _ _ _ _ _ _ d₁ d₂⟩
  intro z hz
  cases List.mem_append.mp hz with
  | inl h => exact hh₁ z h
  | inr h => exact hh₂ z h

/-- The two sides of a provable equation, with their typing. -/
theorem Proves.sides {l r : Term} {α : HolType} (h : Proves axs H (semEqTerm l r α)) :
    Nonempty (Wt [] l α) ∧ Nonempty (Wt [] r α) := by
  obtain ⟨w⟩ := h.isBool
  exact (wt_semEq_inv w).2

def eqConst (α : HolType) : Term :=
  .mk 0 (.const eqName .undef (arrowAt 0 α (arrowAt 0 α (boolAt 0))))

theorem semEq_as_app (l r : Term) (α : HolType) :
    semEqTerm l r α =
      mkAppT (mkAppT (eqConst α) l (arrowAt 0 α (boolAt 0))) r (boolAt 0) := rfl

theorem proves_sym {l r : Term} {α : HolType} (h : Proves axs H (semEqTerm l r α)) :
    Proves axs H (semEqTerm r l α) := by
  obtain ⟨⟨wl⟩, _⟩ := h.sides
  have he : Proves axs H (semEqTerm (eqConst α) (eqConst α)
      (arrowAt 0 α (arrowAt 0 α (boolAt 0)))) := proves_refl (wtEqConst [] α)
  have h₁ := proves_app (proves_app he h) (proves_refl (axs := axs) (H := H) wl)
  rw [← semEq_as_app, ← semEq_as_app] at h₁
  exact proves_eqMp h₁ (proves_refl wl)

theorem proves_trans {a b c : Term} {α : HolType} (h₁ : Proves axs H (semEqTerm a b α))
    (h₂ : Proves axs H (semEqTerm b c α)) : Proves axs H (semEqTerm a c α) := by
  obtain ⟨⟨wa⟩, _⟩ := h₁.sides
  have he : Proves axs H (semEqTerm (mkAppT (eqConst α) a (arrowAt 0 α (boolAt 0)))
      (mkAppT (eqConst α) a (arrowAt 0 α (boolAt 0))) (arrowAt 0 α (boolAt 0))) :=
    proves_refl (Wt.app [] _ a α _ 0 0 (wtEqConst [] α) wa)
  have h₃ := proves_app he h₂
  rw [← semEq_as_app, ← semEq_as_app] at h₃
  exact proves_eqMp h₃ h₁

/-- `deductAntisym` on sets: each side proved with the other as an extra
hypothesis. -/
theorem proves_deduct {t u : Term} (h₁ : Proves axs (fun x => H x ∨ x = u) t)
    (h₂ : Proves axs (fun x => H x ∨ x = t) u) :
    Proves axs H (semEqTerm t u (boolAt 0)) := by
  obtain ⟨hs₁, hh₁, d₁⟩ := h₁
  obtain ⟨hs₂, hh₂, d₂⟩ := h₂
  refine ⟨_, ?_, Deriv.deduct _ _ _ _ d₁ d₂⟩
  intro x hx
  cases List.mem_append.mp hx with
  | inl h =>
    obtain ⟨hm, hne⟩ := List.mem_filter.mp h
    exact (hh₁ x hm).resolve_right (by simpa using hne)
  | inr h =>
    obtain ⟨hm, hne⟩ := List.mem_filter.mp h
    exact (hh₂ x hm).resolve_right (by simpa using hne)

/-- Cut. -/
theorem proves_cut {t c : Term} (h₁ : Proves axs H t)
    (h₂ : Proves axs (fun x => H x ∨ x = t) c) : Proves axs H c :=
  proves_eqMp
    (proves_deduct (h₁.mono fun _ hx => Or.inl hx) h₂)
    h₁

end Proves

/-!
## Truth and falsity
-/

def bTy : HolType := boolAt 0

def idBool' : Term := mkAbsT bTy (.mk 0 (.bvar 0 bTy)) bTy

/-- `(λp. p) = (λp. p)`. -/
def tmT : Term := semEqTerm idBool' idBool' (arrowAt 0 bTy bTy)

def constT : Term := mkAbsT bTy tmT bTy

/-- `(λp. p) = (λp. T)`. -/
def tmF : Term := semEqTerm idBool' constT (arrowAt 0 bTy bTy)

def wtIdBool (Γ : List HolType) : Wt Γ idBool' (arrowAt 0 bTy bTy) :=
  Wt.abs Γ _ bTy bTy 0 0 (Wt.bvar (bTy :: Γ) 0 bTy 0 rfl)

def wtT (Γ : List HolType) : Wt Γ tmT bTy := wtSemEq (wtIdBool Γ) (wtIdBool Γ)

def wtConstT (Γ : List HolType) : Wt Γ constT (arrowAt 0 bTy bTy) :=
  Wt.abs Γ _ bTy bTy 0 0 (wtT (bTy :: Γ))

def wtF : Wt [] tmF bTy := wtSemEq (wtIdBool []) (wtConstT [])

section Falsity

variable {axs : List (List Term × Term)} {H : Term → Prop}

theorem proves_T : Proves axs H tmT := proves_refl (wtIdBool [])

/-- Falsity proves every boolean term. -/
theorem proves_exFalso {q : Term} (wq : Wt [] q bTy) (h : Proves axs H tmF) :
    Proves axs H q := by
  have h₁ : Proves axs H (semEqTerm (mkAppT idBool' q bTy) (mkAppT constT q bTy) bTy) :=
    proves_app h (proves_refl wq)
  have hb₁ : Proves axs H (semEqTerm (mkAppT idBool' q bTy) q bTy) := by
    have := Deriv.beta (axs := axs) bTy (.mk 0 (.bvar 0 bTy)) bTy q
      ⟨Wt.bvar [bTy] 0 bTy 0 rfl⟩ ⟨wq⟩
    simp only [termSubst, if_true] at this
    exact ⟨[], fun _ h => (by cases h), this⟩
  have hb₂ : Proves axs H (semEqTerm (mkAppT constT q bTy) tmT bTy) := by
    have := Deriv.beta (axs := axs) bTy tmT bTy q ⟨wtT [bTy]⟩ ⟨wq⟩
    have hsub : termSubst 0 q tmT = tmT := by
      simp [tmT, semEqTerm, idBool', mkAbsT, termSubst]
    rw [hsub] at this
    exact ⟨[], fun _ h => (by cases h), this⟩
  have hqT : Proves axs H (semEqTerm q tmT bTy) :=
    proves_trans (proves_trans (proves_sym hb₁) h₁) hb₂
  exact proves_eqMp (proves_sym hqT) proves_T

end Falsity

/-!
## Maximal consistent sets
-/

def Consistent (axs : List (List Term × Term)) (H : Term → Prop) : Prop :=
  ¬ Proves axs H tmF

/-- Every consistent set extends to a maximal consistent set. -/
theorem lindenbaum (axs : List (List Term × Term)) (H : Term → Prop)
    (hH : Consistent axs H) :
    ∃ M, Consistent axs M ∧ (∀ x, H x → M x) ∧
      ∀ t, Consistent axs (fun y => M y ∨ y = t) → M t := by
  refine exists_maximal (Consistent axs) ?_ ?_ H hH
  · intro S S' hS hsub hp
    exact hS (hp.mono hsub)
  · intro S hS ⟨hs, hh, d⟩
    exact hS hs hh ⟨hs, fun _ hx => hx, d⟩

section MaxCon

variable {axs : List (List Term × Term)} {M : Term → Prop}
  (hcon : Consistent axs M)
  (hmax : ∀ t, Consistent axs (fun y => M y ∨ y = t) → M t)

include hcon hmax in
/-- A maximal consistent set contains what it proves. -/
theorem maxCon_closed {t : Term} (h : Proves axs M t) : M t := by
  apply hmax
  intro hF
  exact hcon (proves_cut h hF)

include hcon hmax in
/-- A maximal consistent set contains a boolean term or its equation with
falsity. -/
theorem maxCon_decides {t : Term} (wt : Wt [] t bTy) :
    M t ∨ M (semEqTerm t tmF bTy) := by
  by_cases ht : M t
  · exact Or.inl ht
  · refine Or.inr (maxCon_closed hcon hmax ?_)
    have hF : Proves axs (fun y => M y ∨ y = t) tmF :=
      Classical.byContradiction fun hn => ht (hmax t hn)
    exact proves_deduct
      (proves_exFalso wt (proves_assume ⟨wtF⟩ (Or.inr rfl)))
      hF

include hcon in
/-- It does not contain both. -/
theorem maxCon_not_both {t : Term} (wt : Wt [] t bTy) (h₁ : M t)
    (h₂ : M (semEqTerm t tmF bTy)) : False :=
  hcon (proves_eqMp (proves_assume ⟨wtSemEq wt wtF⟩ h₂) (proves_assume ⟨wt⟩ h₁))

end MaxCon

/-!
## The rules are consistent

Falsity says the identity on `bool` is the constantly true function. That is
false in a standard model, so by soundness it has no derivation, and the
empty set is consistent. Lindenbaum's lemma therefore has a set to start
from.
-/

theorem tmF_false (M : Model) : ¬ Holds M tmF := by
  intro h
  obtain ⟨wl, wr, he⟩ := (holds_semEq M).mp h
  rw [denote_unique M wl (wtIdBool []) (), denote_unique M wr (wtConstT []) ()] at he
  have he' : (fun v : Prop => denote M (envWith bTy (Γ := []) v ())
        (Wt.bvar [bTy] 0 bTy 0 rfl)) =
      (fun v : Prop => denote M (envWith bTy (Γ := []) v ()) (wtT [bTy])) := he
  have hF := congrFun he' False
  have hl : denote M (envWith bTy (Γ := []) False ()) (Wt.bvar [bTy] 0 bTy 0 rfl) = False := rfl
  have hr : holds M (wtT [bTy]) (envWith bTy (Γ := []) False ()) :=
    refl_sound M (wtIdBool [bTy]) _
  rw [hl] at hF
  exact hF.mpr hr

theorem rules_consistent : Consistent [] (fun _ => False) := by
  intro ⟨hs, hh, d⟩
  have hnil : hs = [] := by
    cases hs with
    | nil => rfl
    | cons x _ => exact (hh x List.mem_cons_self).elim
  subst hnil
  exact tmF_false unitModel (deriv_sound_pure d unitModel (fun _ hx => by cases hx))

end PanZk.HolMeta
