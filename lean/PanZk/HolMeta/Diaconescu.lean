import PanZk.HolMeta.HolLogic
import PanZk.HolMeta.BoolDefsAx

/-!
Excluded middle from Hilbert choice, inside the ten rules.

`selectAx` is HOL's `SELECT_AX`, `⊢ P x ⇒ P (@P)`, with `P` and `x` free
variables at a type variable, and the connectives the lambda terms of
`HolLogic`. From it alone the ten rules derive `p ∨ ¬p` for every closed
boolean `p` (`proves_em`), by Diaconescu's argument: with
`u = @x. (x = T) ∨ p` and `v = @x. (x = F) ∨ p`, choice gives
`(u = T) ∨ p` and `(v = F) ∨ p`; if `p` then the two predicates are equal
by deductAntisym and abstraction, so `u = v`; hence `u = T` and `v = F`
refute `p`. The predicates are abstractions, so no eta axiom is used.
Double negation elimination follows (`hasDNE_of_select`).
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-- HOL's choice constant `@`. -/
def selName : OTName := ⟨["HOL4", "min", "@"]⟩

def tyA : HolType := .mk 0 (.var "a")

/-- `@ : (α → bool) → α`. -/
def selC (α : HolType) : Term := .mk 0 (.const selName .undef (arrowAt 0 (predTy α) α))

def wtSelC (α : HolType) : Wt [] (selC α) (arrowAt 0 (predTy α) α) := Wt.const [] _ _ _ 0

def selPName : OTName := ⟨["P"]⟩
def selXName : OTName := ⟨["x"]⟩

def selP : Term := .mk 0 (.fvar selPName (predTy tyA))
def selX : Term := .mk 0 (.fvar selXName tyA)

/-- `SELECT_AX`: `⊢ P x ⇒ P (@P)`. -/
def selectAx : List Term × Term :=
  ([], impT (mkAppT selP selX bTy) (mkAppT selP (mkAppT (selC tyA) selP tyA) bTy))

def wtSelectAx : Wt [] selectAx.2 bTy :=
  wtImpT (Wt.app [] _ _ tyA bTy 0 0 (Wt.fvar [] _ _ 0) (Wt.fvar [] _ _ 0))
    (Wt.app [] _ _ tyA bTy 0 0 (Wt.fvar [] _ _ 0)
      (Wt.app [] _ _ (predTy tyA) tyA 0 0 (wtSelC tyA) (Wt.fvar [] _ _ 0)))

theorem tmTySubst_tmT (σ : String → HolType) : tmTySubst σ tmT = tmT := by
  simp [tmT, semEqTerm, idBool', mkAbsT, tmTySubst, bTy, tySubst_arrow, tySubst_bool]

theorem tmTySubst_impT (σ : String → HolType) (p q : Term) :
    tmTySubst σ (impT p q) = impT (tmTySubst σ p) (tmTySubst σ q) := by
  simp [impT, andT, apply2, mkAbsT, mkAppT, tmTySubst_semEq, tmTySubst, tmTySubst_tmT, bin2,
    bTy, tySubst_arrow, tySubst_bool]

theorem fvSubst_tmT (θ : FvMap) : fvSubst θ tmT = tmT := by
  simp [tmT, semEqTerm, idBool', mkAbsT, fvSubst]

theorem fvSubst_semEq (θ : FvMap) (l r : Term) (α : HolType) :
    fvSubst θ (semEqTerm l r α) = semEqTerm (fvSubst θ l) (fvSubst θ r) α := by
  simp [semEqTerm, fvSubst]

theorem fvSubst_impT (θ : FvMap) (p q : Term) :
    fvSubst θ (impT p q) = impT (fvSubst θ p) (fvSubst θ q) := by
  simp [impT, andT, apply2, mkAbsT, mkAppT, fvSubst_semEq, fvSubst, fvSubst_tmT]

section Select

variable {axs : List (List Term × Term)} {H : Term → Prop}

/-- The instance of `SELECT_AX` at `bool`, for a predicate `P` and a
boolean `a`, from any derivation of `selectAx.2`. -/
theorem proves_select_of_deriv (d₀ : Deriv axs [] selectAx.2) {P a : Term}
    (wP : Wt [] P (predTy bTy)) (wa : Wt [] a bTy) :
    Proves axs H (impT (mkAppT P a bTy) (mkAppT P (mkAppT (selC bTy) P bTy) bTy)) := by
  have d₁ := Deriv.instTy _ _ (fun _ => bTy) d₀
  let θ : FvMap := fun n ty =>
    if h : n = selPName ∧ ty = predTy bTy then some ⟨P, h.2 ▸ wP⟩
    else if h : n = selXName ∧ ty = bTy then some ⟨a, h.2 ▸ wa⟩ else none
  have d₂ := Deriv.instTm _ _ θ d₁
  have hP : θ selPName (arrowAt 0 (boolAt 0) (boolAt 0)) = some ⟨P, wP⟩ := dif_pos ⟨rfl, rfl⟩
  have hx : θ selXName (boolAt 0) = some ⟨a, wa⟩ := by
    have h₁ : ¬ (selXName = selPName ∧ boolAt 0 = predTy bTy) := by
      simp [selXName, selPName]
    have h₂ : selXName = selXName ∧ boolAt 0 = bTy := ⟨rfl, rfl⟩
    simp only [θ, dif_neg h₁]
    exact dif_pos ⟨trivial, rfl⟩
  have e : fvSubst θ (tmTySubst (fun _ => bTy) selectAx.2) =
      impT (mkAppT P a bTy) (mkAppT P (mkAppT (selC bTy) P bTy) bTy) := by
    simp only [selectAx, tmTySubst_impT, fvSubst_impT]
    simp only [mkAppT, selP, selX, selC, tmTySubst, tySubst, predTy, tyA, bTy, tySubst_arrow,
      tySubst_bool]
    simp only [fvSubst, hP, hx]
  rw [e] at d₂
  exact ⟨[], fun _ h => (by cases h), d₂⟩

/-- The instance of `SELECT_AX` at `bool`, for a predicate `P` and a
boolean `a`. -/
theorem proves_select (hax : selectAx ∈ axs) {P a : Term} (wP : Wt [] P (predTy bTy))
    (wa : Wt [] a bTy) :
    Proves axs H (impT (mkAppT P a bTy) (mkAppT P (mkAppT (selC bTy) P bTy) bTy)) :=
  proves_select_of_deriv (Deriv.ax _ _ hax ⟨wtSelectAx⟩ (fun _ h => by cases h)) wP wa

end Select

/-!
## Diaconescu's argument
-/

/-- The disjunction's bound name, fresh for `p`. -/
def dn (p : Term) : OTName := freshFor [p]

/-- The predicate's bound name, fresh for `p` and other than `dn p`. -/
def dx (p : Term) : OTName := freshFor [p, bVar (dn p)]

/-- `(a = c) ∨ p`. -/
noncomputable def dD (p c a : Term) : Term := orTn (semEqTerm a c bTy) p (dn p)

/-- `λx. (x = c) ∨ p`. -/
noncomputable def dP (p c : Term) : Term := lamN (dx p) bTy (dD p c (bVar (dx p))) bTy

/-- `@x. (x = c) ∨ p`. -/
noncomputable def dU (p c : Term) : Term := mkAppT (selC bTy) (dP p c) bTy

section Diaconescu

variable {axs : List (List Term × Term)} {H : Term → Prop}
variable {p : Term} (wp : Wt [] p bTy)

theorem dn_fresh (p : Term) : fvFree (dn p) bTy p := freshFor_fresh (by simp) _

theorem dx_fresh (p : Term) : fvFree (dx p) bTy p := freshFor_fresh (by simp) _

theorem dx_ne (p : Term) : ¬ (dn p = dx p ∧ bTy = bTy) :=
  freshFor_fresh (ts := [p, bVar (dn p)]) (t := bVar (dn p)) (by simp) bTy

include wp

noncomputable def wtDD {c a : Term} (wc : Wt [] c bTy) (wa : Wt [] a bTy) :
    Wt [] (dD p c a) bTy :=
  wtOrTn (dn p) (wtSemEq wa wc) wp

noncomputable def wtDP {c : Term} (wc : Wt [] c bTy) : Wt [] (dP p c) (predTy bTy) :=
  wtLamN (dx p) bTy (wtDD wp wc (Wt.fvar [] (dx p) bTy 0))

noncomputable def wtDU {c : Term} (wc : Wt [] c bTy) : Wt [] (dU p c) bTy :=
  Wt.app [] _ _ (predTy bTy) bTy 0 0 (wtSelC bTy) (wtDP wp wc)

omit wp in
theorem fvFree_dU {c : Term} (hc : ∀ z tz, fvFree z tz c) : fvFree (dn p) bTy (dU p c) :=
  show True ∧ fvFree (dn p) bTy (dP p c) from
    ⟨trivial, fvFree_lamN _ _ _ (fvFree_orTn _
      (fvFree_semEq _ (show ¬ (dx p = dn p ∧ bTy = bTy) from
        fun h => dx_ne p ⟨h.1.symm, rfl⟩) (hc _ _)) (dn_fresh p))⟩

omit wp in
theorem dD_repl {c a : Term} (hc : ∀ z tz, fvFree z tz c) (ha : fvFree (dn p) bTy a) :
    fvRepl (dx p) bTy a (dD p c (bVar (dx p))) = dD p c a := by
  unfold dD orTn
  rw [fvRepl_forallN (fun h => dx_ne p ⟨h.1.symm, rfl⟩) ha, fvRepl_orBody, fvRepl_semEq,
    fvRepl_bVar_self, fvRepl_free c (hc _ _), fvRepl_free p (dx_fresh p),
    fvRepl_free (bVar (dn p)) (dx_ne p)]

/-- `P a` is `(a = c) ∨ p`. -/
theorem proves_dP_app {c a : Term} (wc : Wt [] c bTy) (hc : ∀ z tz, fvFree z tz c)
    (wa : Wt [] a bTy) (ha : fvFree (dn p) bTy a) :
    Proves axs H (semEqTerm (mkAppT (dP p c) a bTy) (dD p c a) bTy) := by
  have h : Proves axs H (semEqTerm (mkAppT (dP p c) a bTy)
      (fvRepl (dx p) bTy a (dD p c (bVar (dx p)))) bTy) :=
    proves_lamN_beta (wtDD wp wc (Wt.fvar [] (dx p) bTy 0)) wa
  rwa [dD_repl hc ha] at h

/-- Choice gives `(u = c) ∨ p`. -/
theorem proves_dU_of_deriv (d₀ : Deriv axs [] selectAx.2) {c : Term} (wc : Wt [] c bTy)
    (hc : ∀ z tz, fvFree z tz c) : Proves axs H (dD p c (dU p c)) := by
  have hcc : Proves axs H (dD p c c) :=
    proves_or_intro (wtSemEq wc wc) wp (fvFree_semEq _ (hc _ _) (hc _ _)) (dn_fresh p)
      (Or.inl rfl) (proves_refl wc)
  have hPc : Proves axs H (mkAppT (dP p c) c bTy) :=
    proves_eqMp (proves_sym (proves_dP_app wp wc hc wc (hc _ _))) hcc
  have hPu := proves_imp_elim (Wt.app [] _ _ bTy bTy 0 0 (wtDP wp wc) wc)
    (Wt.app [] _ _ bTy bTy 0 0 (wtDP wp wc) (wtDU wp wc))
    (proves_select_of_deriv d₀ (wtDP wp wc) wc) hPc
  exact proves_eqMp (proves_dP_app wp wc hc (wtDU wp wc) (fvFree_dU hc)) hPu

/-- Choice gives `(u = c) ∨ p`. -/
theorem proves_dU (hax : selectAx ∈ axs) {c : Term} (wc : Wt [] c bTy)
    (hc : ∀ z tz, fvFree z tz c) : Proves axs H (dD p c (dU p c)) :=
  proves_dU_of_deriv wp (Deriv.ax _ _ hax ⟨wtSelectAx⟩ (fun _ h => by cases h)) wc hc

/-- From `p`, the two choices are equal. -/
theorem proves_dU_eq : Proves axs (fun x => x = p) (semEqTerm (dU p tmT) (dU p tmF) bTy) := by
  have side : ∀ {c : Term}, Wt [] c bTy → (∀ z tz, fvFree z tz c) →
      ∀ {K : Term → Prop}, K p → Proves axs K (dD p c (bVar (dx p))) := by
    intro c wc hc K hK
    exact proves_or_intro (wtSemEq (Wt.fvar [] _ _ 0) wc) wp
      (fvFree_semEq _ (fun h => dx_ne p ⟨h.1.symm, rfl⟩) (hc _ _)) (dn_fresh p)
      (Or.inr rfl) (proves_assume ⟨wp⟩ hK)
  have hT : ∀ z tz, fvFree z tz tmT := fvFree_tmT
  have hF : ∀ z tz, fvFree z tz tmF := fvFree_tmF
  have heq : Proves axs (fun x => x = p)
      (semEqTerm (dD p tmT (bVar (dx p))) (dD p tmF (bVar (dx p))) bTy) :=
    proves_deduct (side (wtT []) hT (Or.inl rfl)) (side wtF hF (Or.inl rfl))
  have hP : Proves axs (fun x => x = p) (semEqTerm (dP p tmT) (dP p tmF) (predTy bTy)) :=
    proves_lamN_congr (fun h hh => hh ▸ dx_fresh p) heq
  exact proves_app (proves_refl (wtSelC bTy)) hP

/-- Excluded middle from any derivation of `selectAx.2`. -/
theorem proves_em_of_deriv (d₀ : Deriv axs [] selectAx.2) :
    Proves axs H (orTn p (neg p) (dn p)) := by
  have hT : ∀ z tz, fvFree z tz tmT := fvFree_tmT
  have hF : ∀ z tz, fvFree z tz tmF := fvFree_tmF
  have wem := wtOrTn (dn p) wp (wtNeg wp)
  have hnp : fvFree (dn p) bTy (neg p) := fvFree_semEq _ (dn_fresh p) (hF _ _)
  have left : ∀ {K : Term → Prop}, K p → Proves axs K (orTn p (neg p) (dn p)) := fun hK =>
    proves_or_intro wp (wtNeg wp) (dn_fresh p) hnp (Or.inl rfl) (proves_assume ⟨wp⟩ hK)
  have wuT := wtSemEq (wtDU wp (wtT [])) (wtT [])
  have wuF := wtSemEq (wtDU wp wtF) wtF
  refine proves_or_elim wuT wp wem (fvFree_semEq _ (fvFree_dU hT) (hT _ _)) (dn_fresh p)
    (proves_dU_of_deriv wp d₀ (wtT []) hT) ?_ (left (Or.inr rfl))
  refine proves_or_elim wuF wp wem (fvFree_semEq _ (fvFree_dU hF) (hF _ _)) (dn_fresh p)
    (proves_dU_of_deriv wp d₀ wtF hF) ?_ (left (Or.inr rfl))
  refine proves_or_intro wp (wtNeg wp) (dn_fresh p) hnp (Or.inr rfl) ?_
  let uT := semEqTerm (dU p tmT) tmT bTy
  let uF := semEqTerm (dU p tmF) tmF bTy
  refine proves_deduct (proves_exFalso wp (proves_assume ⟨wtF⟩ (Or.inr rfl))) ?_
  have euT : Proves axs (fun x => ((H x ∨ x = uT) ∨ x = uF) ∨ x = p) uT :=
    proves_assume ⟨wuT⟩ (Or.inl (Or.inl (Or.inr rfl)))
  have euF : Proves axs (fun x => ((H x ∨ x = uT) ∨ x = uF) ∨ x = p) uF :=
    proves_assume ⟨wuF⟩ (Or.inl (Or.inr rfl))
  have euu : Proves axs (fun x => ((H x ∨ x = uT) ∨ x = uF) ∨ x = p)
      (semEqTerm (dU p tmT) (dU p tmF) bTy) :=
    (proves_dU_eq wp).mono fun _ hx => Or.inr hx
  exact proves_eqMp (proves_trans (proves_trans (proves_sym euT) euu) euF) proves_T

/-- Excluded middle. -/
theorem proves_em (hax : selectAx ∈ axs) :
    Proves axs H (orTn p (neg p) (dn p)) :=
  proves_em_of_deriv wp (Deriv.ax _ _ hax ⟨wtSelectAx⟩ (fun _ h => by cases h))

end Diaconescu

/-- Any theory deriving `selectAx.2` eliminates double negation. -/
theorem hasDNE_of_deriv_select {axs : List (List Term × Term)} (d₀ : Deriv axs [] selectAx.2) :
    HasDNE axs := by
  intro H t ⟨wt⟩ hnn
  refine proves_or_elim wt (wtNeg wt) wt (dn_fresh t)
    (fvFree_semEq _ (dn_fresh t) (fvFree_tmF _ _)) (proves_em_of_deriv wt d₀)
    (proves_assume ⟨wt⟩ (Or.inr rfl)) ?_
  exact proves_exFalso wt (proves_eqMp (hnn.mono fun _ hx => Or.inl hx)
    (proves_assume ⟨wtNeg wt⟩ (Or.inr rfl)))

/-- A theory with `SELECT_AX` eliminates double negation. -/
theorem hasDNE_of_select {axs : List (List Term × Term)} (hax : selectAx ∈ axs) :
    HasDNE axs :=
  hasDNE_of_deriv_select (Deriv.ax _ _ hax ⟨wtSelectAx⟩ (fun _ h => by cases h))

/-!
## Real HOL4 constant spellings (`bool_defs.ot.art` / `SELECT_AX` + `ETA_AX`)

Connects `hasDNE_of_deriv_select` directly to the actual HOL4 constant spellings
exported by `bool_defs.ot.art` (`BoolDefs.ax0`, `ax1`, `ax2`, `ax3`, `ax10`) and
HOL4's `ETA_AX`, discharging `HasDNE` for real HOL4 OpenTheory theories without
any synthetic axiom encoding.
-/

/-- HOL4's `ETA_AX`: `|- HOL4.bool.! (\f : A -> B. (\x : A. f x) = f)`. -/
def hol4EtaAx : List Term × Term :=
  open BaseTerms in
  ([], ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar (ar (tv "A") (tv "B")) bo) bo))
    (lm (ar (tv "A") (tv "B"))
      (ap (ap (cn ⟨["="]⟩ (ar (ar (tv "A") (tv "B")) (ar (ar (tv "A") (tv "B")) bo)))
        (lm (tv "A") (ap (bv 1 (ar (tv "A") (tv "B"))) (bv 0 (tv "A")) (tv "B"))
          (ar (tv "A") (tv "B")))
        (ar (ar (tv "A") (tv "B")) bo))
        (bv 0 (ar (tv "A") (tv "B"))) bo)
      (ar (ar (tv "A") (tv "B")) bo)) bo)

/-- HOL4's `SELECT_AX` as exported by `bool_defs.ot.art` (`BoolDefs.ax10`). -/
def hol4SelectAx : List Term × Term := ([], BoolDefs.ax10)
def hol4TAx : List Term × Term := ([], BoolDefs.ax0)
def hol4ImpDefAx : List Term × Term := ([], BoolDefs.ax1)
def hol4AllDefAx : List Term × Term := ([], BoolDefs.ax2)
def hol4AndDefAx : List Term × Term := ([], BoolDefs.ax3)

private def wtHol4T : Wt [] BoolDefs.ax0 bTy :=
  Wt.const [] _ _ _ 0

private def wtHol4ImpDef : Wt [] BoolDefs.ax1 bTy := by
  dsimp only [BoolDefs.ax1, BaseTerms.cn, BaseTerms.ap, BaseTerms.lm, BaseTerms.bv, BaseTerms.bo,
    BaseTerms.ar]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const)

private def wtHol4AllDef : Wt [] BoolDefs.ax2 bTy := by
  dsimp only [BoolDefs.ax2, BaseTerms.cn, BaseTerms.ap, BaseTerms.lm, BaseTerms.bv, BaseTerms.bo,
    BaseTerms.ar, BaseTerms.tv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const)

private def wtHol4AndDef : Wt [] BoolDefs.ax3 bTy := by
  dsimp only [BoolDefs.ax3, BaseTerms.cn, BaseTerms.ap, BaseTerms.lm, BaseTerms.bv, BaseTerms.bo,
    BaseTerms.ar]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const)

private def wtHol4Select : Wt [] BoolDefs.ax10 bTy := by
  dsimp only [BoolDefs.ax10, BaseTerms.cn, BaseTerms.ap, BaseTerms.lm, BaseTerms.bv, BaseTerms.bo,
    BaseTerms.ar, BaseTerms.tv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const)

/-- From a `Proves axs (fun _ => False) t`, extract a hypothesis-free `Deriv axs [] t`. -/
theorem deriv_nil_of_proves {axs : List (List Term × Term)} {t : Term}
    (h : Proves axs (fun _ => False) t) : Deriv axs [] t := by
  obtain ⟨hs, hh, d⟩ := h
  cases hs with
  | nil => exact d
  | cons x _ => exact (hh x List.mem_cons_self).elim

/-- From HOL4's `T`, `==>`, `!`, `/\` definitions and `SELECT_AX` (exact spellings
from `bool_defs.ot.art`), the kernel derives `selectAx.2`. -/
theorem deriv_selectAx_of_hol4 {axs : List (List Term × Term)}
    (hT : hol4TAx ∈ axs) (hImp : hol4ImpDefAx ∈ axs) (hAll : hol4AllDefAx ∈ axs)
    (hAnd : hol4AndDefAx ∈ axs) (hSel : hol4SelectAx ∈ axs) :
    Deriv axs [] selectAx.2 := by
  apply deriv_nil_of_proves
  let H : Term → Prop := fun _ => False
  have axP : ∀ {t : Term} (w : Wt [] t bTy), ([], t) ∈ axs → Proves axs H t :=
    fun w hm => proves_of_deriv (fun _ h => by cases h) (Deriv.ax [] _ hm ⟨w⟩ (fun _ h => by cases h))
  -- 1. `HOL4.bool.T = tmT`
  have hTeq : Proves axs H (semEqTerm BoolDefs.ax0 tmT bTy) :=
    proves_toEqT (axP wtHol4T hT)
  -- 2. `HOL4.bool.!` at any type `α` equals `allT α`
  have hAllEq : ∀ α : HolType,
      Proves axs H (semEqTerm
        (.mk 0 (.const ⟨["HOL4", "bool", "!"]⟩ .undef (arrowAt 0 (predTy α) bTy)))
        (allT α) (arrowAt 0 (predTy α) bTy)) := by
    intro α
    have dAll : Deriv axs [] (tmTySubst (fun _ => α) BoolDefs.ax2) :=
      Deriv.instTy [] _ (fun _ => α)
        (Deriv.ax [] _ hAll ⟨wtHol4AllDef⟩ (fun _ h => by cases h))
    have pAll : Proves axs H (tmTySubst (fun _ => α) BoolDefs.ax2) :=
      proves_of_deriv (fun _ h => by cases h) dAll
    -- Replace `HOL4.bool.T` inside `λP. P = (λx. HOL4.bool.T)` with `tmT`
    have wC : Wt [bTy]
        (mkAbsT (predTy α)
          (semEqTerm (.mk 0 (.bvar 0 (predTy α)))
            (mkAbsT α (.mk 0 (.bvar 2 bTy)) bTy) (predTy α)) bTy)
        (arrowAt 0 (predTy α) bTy) :=
      Wt.abs [bTy] _ (predTy α) bTy 0 0
        (wtSemEq (Wt.bvar [predTy α, bTy] 0 (predTy α) 0 rfl)
          (Wt.abs [predTy α, bTy] _ α bTy 0 0 (Wt.bvar [α, predTy α, bTy] 2 bTy 0 rfl)))
    have hSub := proves_congr wC wtHol4T (wtT []) hTeq
    have hL : tmTySubst (fun _ => α) BoolDefs.ax2 =
        semEqTerm
          (.mk 0 (.const ⟨["HOL4", "bool", "!"]⟩ .undef (arrowAt 0 (predTy α) bTy)))
          (termSubst 0 BoolDefs.ax0 (mkAbsT (predTy α)
            (semEqTerm (.mk 0 (.bvar 0 (predTy α)))
              (mkAbsT α (.mk 0 (.bvar 2 bTy)) bTy) (predTy α)) bTy))
          (arrowAt 0 (predTy α) bTy) := by
      simp [BoolDefs.ax2, BaseTerms.cn, BaseTerms.ap, BaseTerms.lm, BaseTerms.bv, BaseTerms.bo,
        BaseTerms.ar, BaseTerms.tv, semEqTerm, eqName, mkAbsT, predTy, bTy, termSubst, tmTySubst,
        tySubst, tySubstList, boolAt, arrowAt, BoolDefs.ax0]
    have hR : termSubst 0 tmT (mkAbsT (predTy α)
        (semEqTerm (.mk 0 (.bvar 0 (predTy α)))
          (mkAbsT α (.mk 0 (.bvar 2 bTy)) bTy) (predTy α)) bTy) = allT α := by
      simp [allT, constTα, semEqTerm, mkAbsT, predTy, bTy, termSubst, boolAt, arrowAt]
    rw [hL] at pAll
    rw [hR] at hSub
    exact proves_trans pAll hSub
  -- 3. `HOL4.bool./\` applied to `p, q` equals `andT p q`
  have hAndEq : ∀ {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy),
      Proves axs H (semEqTerm
        (mkAppT (mkAppT (.mk 0 (.const ⟨["HOL4", "bool", "/\\"]⟩ .undef bin2)) p (arrowAt 0 bTy bTy)) q bTy)
        (andT p q) bTy) := by
    intro p q wp wq
    have pAnd := axP wtHol4AndDef hAnd
    have h1 := proves_app (proves_app pAnd (proves_refl wp)) (proves_refl wq)
    let innerBody :=
      semEqTerm
        (mkAbsT bin2 (apply2 (.mk 0 (.bvar 2 bTy)) (.mk 0 (.bvar 1 bTy))) bTy)
        (mkAbsT bin2 (apply2 BoolDefs.ax0 BoolDefs.ax0) bTy)
        (arrowAt 0 bin2 bTy)
    have wInner : Wt [bTy, bTy] innerBody bTy :=
      wtSemEq
        (Wt.abs [bTy, bTy] _ bin2 bTy 0 0
          (wtApply2 (Wt.bvar [bin2, bTy, bTy] 2 bTy 0 rfl) (Wt.bvar [bin2, bTy, bTy] 1 bTy 0 rfl)))
        (Wt.abs [bTy, bTy] _ bin2 bTy 0 0
          (wtApply2 (Wt.const [bin2, bTy, bTy] _ _ _ 0) (Wt.const [bin2, bTy, bTy] _ _ _ 0)))
    have hb1 := proves_beta (axs := axs) (H := H) (Wt.abs [bTy] innerBody bTy bTy 0 0 wInner) wp
    have hb1q := proves_app hb1 (proves_refl wq)
    have wMid : Wt [bTy]
        (semEqTerm
          (mkAbsT bin2 (apply2 p (.mk 0 (.bvar 1 bTy))) bTy)
          (mkAbsT bin2 (apply2 BoolDefs.ax0 BoolDefs.ax0) bTy)
          (arrowAt 0 bin2 bTy)) bTy :=
      wtSemEq
        (Wt.abs [bTy] _ bin2 bTy 0 0
          (wtApply2 (weakenR [bin2, bTy] (Γ := []) wp) (Wt.bvar [bin2, bTy] 1 bTy 0 rfl)))
        (Wt.abs [bTy] _ bin2 bTy 0 0
          (wtApply2 (Wt.const [bin2, bTy] _ _ _ 0) (Wt.const [bin2, bTy] _ _ _ 0)))
    have hb2 := proves_beta (axs := axs) (H := H) wMid wq
    have eSub1 : termSubst 0 p (Term.mk 0 (.abs bTy innerBody (arrowAt 0 bTy bTy))) =
        mkAbsT bTy
          (semEqTerm
            (mkAbsT bin2 (apply2 p (.mk 0 (.bvar 1 bTy))) bTy)
            (mkAbsT bin2 (apply2 BoolDefs.ax0 BoolDefs.ax0) bTy)
            (arrowAt 0 bin2 bTy)) bTy := by
      simp [innerBody, semEqTerm, mkAbsT, apply2, mkAppT, termSubst, BoolDefs.ax0, BaseTerms.cn]
    have eSub2 : termSubst 0 q
        (semEqTerm
          (mkAbsT bin2 (apply2 p (.mk 0 (.bvar 1 bTy))) bTy)
          (mkAbsT bin2 (apply2 BoolDefs.ax0 BoolDefs.ax0) bTy)
          (arrowAt 0 bin2 bTy)) =
        semEqTerm
          (mkAbsT bin2 (apply2 p q) bTy)
          (mkAbsT bin2 (apply2 BoolDefs.ax0 BoolDefs.ax0) bTy)
          (arrowAt 0 bin2 bTy) := by
      simp [semEqTerm, mkAbsT, apply2, mkAppT, termSubst, BoolDefs.ax0, BaseTerms.cn,
        termSubst_closed _ p 1 (lcAt_mono p (Nat.zero_le _) (wt_lc wp))]
    rw [eSub1] at hb1q
    rw [eSub2] at hb2
    have wC : Wt [bTy]
        (semEqTerm
          (mkAbsT bin2 (apply2 p q) bTy)
          (mkAbsT bin2 (apply2 (.mk 0 (.bvar 1 bTy)) (.mk 0 (.bvar 1 bTy))) bTy)
          (arrowAt 0 bin2 bTy)) bTy :=
      wtSemEq
        (Wt.abs [bTy] _ bin2 bTy 0 0
          (wtApply2 (weakenR [bin2, bTy] (Γ := []) wp) (weakenR [bin2, bTy] (Γ := []) wq)))
        (Wt.abs [bTy] _ bin2 bTy 0 0
          (wtApply2 (Wt.bvar [bin2, bTy] 1 bTy 0 rfl) (Wt.bvar [bin2, bTy] 1 bTy 0 rfl)))
    have hTsub := proves_congr wC wtHol4T (wtT []) hTeq
    have eT1 : termSubst 0 BoolDefs.ax0
        (semEqTerm
          (mkAbsT bin2 (apply2 p q) bTy)
          (mkAbsT bin2 (apply2 (.mk 0 (.bvar 1 bTy)) (.mk 0 (.bvar 1 bTy))) bTy)
          (arrowAt 0 bin2 bTy)) =
        semEqTerm
          (mkAbsT bin2 (apply2 p q) bTy)
          (mkAbsT bin2 (apply2 BoolDefs.ax0 BoolDefs.ax0) bTy)
          (arrowAt 0 bin2 bTy) := by
      simp [semEqTerm, mkAbsT, apply2, mkAppT, termSubst,
        termSubst_closed _ p 1 (lcAt_mono p (Nat.zero_le _) (wt_lc wp)),
        termSubst_closed _ q 1 (lcAt_mono q (Nat.zero_le _) (wt_lc wq))]
    have eT2 : termSubst 0 tmT
        (semEqTerm
          (mkAbsT bin2 (apply2 p q) bTy)
          (mkAbsT bin2 (apply2 (.mk 0 (.bvar 1 bTy)) (.mk 0 (.bvar 1 bTy))) bTy)
          (arrowAt 0 bin2 bTy)) = andT p q := by
      simp [andT, semEqTerm, mkAbsT, apply2, mkAppT, termSubst,
        termSubst_closed _ p 1 (lcAt_mono p (Nat.zero_le _) (wt_lc wp)),
        termSubst_closed _ q 1 (lcAt_mono q (Nat.zero_le _) (wt_lc wq))]
    rw [eT1, eT2] at hTsub
    have h1' : Proves axs H (semEqTerm
        (mkAppT (mkAppT (.mk 0 (.const ⟨["HOL4", "bool", "/\\"]⟩ .undef bin2)) p (arrowAt 0 bTy bTy)) q bTy)
        (mkAppT (mkAppT (mkAbsT bTy (Term.mk 0 (.abs bTy innerBody (arrowAt 0 bTy bTy))) (arrowAt 0 bTy bTy)) p (arrowAt 0 bTy bTy)) q bTy)
        bTy) := h1
    exact proves_trans (proves_trans (proves_trans h1' hb1q) hb2) hTsub
  -- 4. `HOL4.min.==>` applied to `p, q` equals `impT p q`
  have hImpEq : ∀ {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy),
      Proves axs H (semEqTerm
        (mkAppT (mkAppT (.mk 0 (.const ⟨["HOL4", "min", "==>"]⟩ .undef bin2)) p (arrowAt 0 bTy bTy)) q bTy)
        (impT p q) bTy) := by
    intro p q wp wq
    have pImp := axP wtHol4ImpDef hImp
    have h1 := proves_app (proves_app pImp (proves_refl wp)) (proves_refl wq)
    let innerBody :=
      semEqTerm
        (mkAppT (mkAppT (.mk 0 (.const ⟨["HOL4", "bool", "/\\"]⟩ .undef bin2))
          (.mk 0 (.bvar 1 bTy)) (arrowAt 0 bTy bTy)) (.mk 0 (.bvar 0 bTy)) bTy)
        (.mk 0 (.bvar 1 bTy)) bTy
    have wInner : Wt [bTy, bTy] innerBody bTy :=
      wtSemEq
        (Wt.app [bTy, bTy] _ _ bTy bTy 0 0
          (Wt.app [bTy, bTy] _ _ bTy (arrowAt 0 bTy bTy) 0 0
            (Wt.const [bTy, bTy] _ _ _ 0) (Wt.bvar [bTy, bTy] 1 bTy 0 rfl))
          (Wt.bvar [bTy, bTy] 0 bTy 0 rfl))
        (Wt.bvar [bTy, bTy] 1 bTy 0 rfl)
    have hb1 := proves_beta (axs := axs) (H := H) (Wt.abs [bTy] innerBody bTy bTy 0 0 wInner) wp
    have hb1q := proves_app hb1 (proves_refl wq)
    have wMid : Wt [bTy]
        (semEqTerm
          (mkAppT (mkAppT (.mk 0 (.const ⟨["HOL4", "bool", "/\\"]⟩ .undef bin2))
            p (arrowAt 0 bTy bTy)) (.mk 0 (.bvar 0 bTy)) bTy)
          p bTy) bTy :=
      wtSemEq
        (Wt.app [bTy] _ _ bTy bTy 0 0
          (Wt.app [bTy] _ _ bTy (arrowAt 0 bTy bTy) 0 0
            (Wt.const [bTy] _ _ _ 0) (weakenR [bTy] (Γ := []) wp))
          (Wt.bvar [bTy] 0 bTy 0 rfl))
        (weakenR [bTy] (Γ := []) wp)
    have hb2 := proves_beta (axs := axs) (H := H) wMid wq
    have eSub1 : termSubst 0 p (Term.mk 0 (.abs bTy innerBody (arrowAt 0 bTy bTy))) =
        mkAbsT bTy
          (semEqTerm
            (mkAppT (mkAppT (.mk 0 (.const ⟨["HOL4", "bool", "/\\"]⟩ .undef bin2))
              p (arrowAt 0 bTy bTy)) (.mk 0 (.bvar 0 bTy)) bTy)
            p bTy) bTy := by
      simp [innerBody, semEqTerm, mkAbsT, mkAppT, termSubst]
    have eSub2 : termSubst 0 q
        (semEqTerm
          (mkAppT (mkAppT (.mk 0 (.const ⟨["HOL4", "bool", "/\\"]⟩ .undef bin2))
            p (arrowAt 0 bTy bTy)) (.mk 0 (.bvar 0 bTy)) bTy)
          p bTy) =
        semEqTerm
          (mkAppT (mkAppT (.mk 0 (.const ⟨["HOL4", "bool", "/\\"]⟩ .undef bin2))
            p (arrowAt 0 bTy bTy)) q bTy)
          p bTy := by
      simp [semEqTerm, mkAppT, termSubst, termSubst_closed _ p 0 (wt_lc wp)]
    rw [eSub1] at hb1q
    rw [eSub2] at hb2
    have hEqAnd : Proves axs H (semEqTerm
        (semEqTerm
          (mkAppT (mkAppT (.mk 0 (.const ⟨["HOL4", "bool", "/\\"]⟩ .undef bin2))
            p (arrowAt 0 bTy bTy)) q bTy)
          p bTy)
        (impT p q) bTy) :=
      proves_app (proves_app (proves_refl (wtEqConst [] bTy)) (hAndEq wp wq)) (proves_refl wp)
    have h1' : Proves axs H (semEqTerm
        (mkAppT (mkAppT (.mk 0 (.const ⟨["HOL4", "min", "==>"]⟩ .undef bin2)) p (arrowAt 0 bTy bTy)) q bTy)
        (mkAppT (mkAppT (mkAbsT bTy (Term.mk 0 (.abs bTy innerBody (arrowAt 0 bTy bTy))) (arrowAt 0 bTy bTy)) p (arrowAt 0 bTy bTy)) q bTy)
        bTy) := h1
    exact proves_trans (proves_trans (proves_trans h1' hb1q) hb2) hEqAnd
  -- 5. Instantiate `BoolDefs.ax10` at type variable `"a"` and eliminate both `HOL4.bool.!` quantifiers
  have dSel : Deriv axs [] (tmTySubst (fun _ => tyA) BoolDefs.ax10) :=
    Deriv.instTy [] _ (fun _ => tyA)
      (Deriv.ax [] _ hSel ⟨wtHol4Select⟩ (fun _ h => by cases h))
  have pSel : Proves axs H (tmTySubst (fun _ => tyA) BoolDefs.ax10) :=
    proves_of_deriv (fun _ h => by cases h) dSel
  let bodyX :=
    mkAppT (mkAppT (.mk 0 (.const ⟨["HOL4", "min", "==>"]⟩ .undef bin2))
      (mkAppT (.mk 0 (.bvar 1 (predTy tyA))) (.mk 0 (.bvar 0 tyA)) bTy) (arrowAt 0 bTy bTy))
      (mkAppT (.mk 0 (.bvar 1 (predTy tyA)))
        (mkAppT (selC tyA) (.mk 0 (.bvar 1 (predTy tyA))) tyA) bTy) bTy
  let bodyP :=
    mkAppT (.mk 0 (.const ⟨["HOL4", "bool", "!"]⟩ .undef (arrowAt 0 (predTy tyA) bTy)))
      (mkAbsT tyA bodyX bTy) bTy
  have wBodyX : Wt [tyA, predTy tyA] bodyX bTy :=
    Wt.app _ _ _ bTy bTy 0 0
      (Wt.app _ _ _ bTy (arrowAt 0 bTy bTy) 0 0
        (Wt.const _ _ _ _ 0)
        (Wt.app _ _ _ tyA bTy 0 0
          (Wt.bvar _ 1 (predTy tyA) 0 rfl) (Wt.bvar _ 0 tyA 0 rfl)))
      (Wt.app _ _ _ tyA bTy 0 0
        (Wt.bvar _ 1 (predTy tyA) 0 rfl)
        (Wt.app _ _ _ (predTy tyA) tyA 0 0 (Wt.const _ _ _ _ 0) (Wt.bvar _ 1 (predTy tyA) 0 rfl)))
  have wBodyP : Wt [predTy tyA] bodyP bTy :=
    Wt.app _ _ _ (predTy tyA) bTy 0 0 (Wt.const _ _ _ _ 0) (Wt.abs _ bodyX tyA bTy 0 0 wBodyX)
  have hSelShape : tmTySubst (fun _ => tyA) BoolDefs.ax10 =
      mkAppT (.mk 0 (.const ⟨["HOL4", "bool", "!"]⟩ .undef (arrowAt 0 (predTy (predTy tyA)) bTy)))
        (mkAbsT (predTy tyA) bodyP bTy) bTy := by
    simp [BoolDefs.ax10, bodyP, bodyX, BaseTerms.cn, BaseTerms.ap, BaseTerms.lm, BaseTerms.bv,
      BaseTerms.bo, BaseTerms.ar, BaseTerms.tv, mkAppT, mkAbsT, selC, selName, predTy, tyA, bTy,
      bin2, tmTySubst, tySubst, tySubstList, boolAt, arrowAt]
  rw [hSelShape] at pSel
  have pAllP : Proves axs H (forallE (predTy tyA) bodyP) :=
    proves_eqMp (proves_app (hAllEq (predTy tyA)) (proves_refl (Wt.abs [] bodyP (predTy tyA) bTy 0 0 wBodyP))) pSel
  have pInstP : Proves axs H (termSubst 0 selP bodyP) :=
    proves_forall_elim wBodyP (Wt.fvar [] selPName (predTy tyA) 0) pAllP
  let bodyX' :=
    mkAppT (mkAppT (.mk 0 (.const ⟨["HOL4", "min", "==>"]⟩ .undef bin2))
      (mkAppT selP (.mk 0 (.bvar 0 tyA)) bTy) (arrowAt 0 bTy bTy))
      (mkAppT selP (mkAppT (selC tyA) selP tyA) bTy) bTy
  have eInstP : termSubst 0 selP bodyP =
      mkAppT (.mk 0 (.const ⟨["HOL4", "bool", "!"]⟩ .undef (arrowAt 0 (predTy tyA) bTy)))
        (mkAbsT tyA bodyX' bTy) bTy := by
    simp [bodyP, bodyX, bodyX', selP, mkAppT, mkAbsT, selC, termSubst]
  rw [eInstP] at pInstP
  have wBodyX' : Wt [tyA] bodyX' bTy :=
    Wt.app _ _ _ bTy bTy 0 0
      (Wt.app _ _ _ bTy (arrowAt 0 bTy bTy) 0 0
        (Wt.const _ _ _ _ 0)
        (Wt.app _ _ _ tyA bTy 0 0 (Wt.fvar _ _ _ 0) (Wt.bvar _ 0 tyA 0 rfl)))
      (Wt.app _ _ _ tyA bTy 0 0
        (Wt.fvar _ _ _ 0)
        (Wt.app _ _ _ (predTy tyA) tyA 0 0 (Wt.const _ _ _ _ 0) (Wt.fvar _ _ _ 0)))
  have pAllX : Proves axs H (forallE tyA bodyX') :=
    proves_eqMp (proves_app (hAllEq tyA) (proves_refl (Wt.abs [] bodyX' tyA bTy 0 0 wBodyX'))) pInstP
  have pInstX : Proves axs H (termSubst 0 selX bodyX') :=
    proves_forall_elim wBodyX' (Wt.fvar [] selXName tyA 0) pAllX
  have eInstX : termSubst 0 selX bodyX' =
      mkAppT (mkAppT (.mk 0 (.const ⟨["HOL4", "min", "==>"]⟩ .undef bin2))
        (mkAppT selP selX bTy) (arrowAt 0 bTy bTy))
        (mkAppT selP (mkAppT (selC tyA) selP tyA) bTy) bTy := by
    simp [bodyX', selP, selX, selC, mkAppT, termSubst]
  rw [eInstX] at pInstX
  have wL : Wt [] (mkAppT selP selX bTy) bTy :=
    Wt.app [] _ _ tyA bTy 0 0 (Wt.fvar [] _ _ 0) (Wt.fvar [] _ _ 0)
  have wR : Wt [] (mkAppT selP (mkAppT (selC tyA) selP tyA) bTy) bTy :=
    Wt.app [] _ _ tyA bTy 0 0 (Wt.fvar [] _ _ 0)
      (Wt.app [] _ _ (predTy tyA) tyA 0 0 (wtSelC tyA) (Wt.fvar [] _ _ 0))
  exact proves_eqMp (hImpEq wL wR) pInstX

/-- `hasDNE_of_choice_eta`: any theory containing the HOL4 constant-spelling
`SELECT_AX` (and `ETA_AX`, together with the HOL4 definitions of `T`, `==>`,
`!`, `/\` from `bool_defs.ot.art`) eliminates double negation inside `Deriv`.
Diaconescu's argument derives excluded middle without using eta; `heta` is
accepted so callers with HOL4's standard `(SELECT_AX, ETA_AX)` axiom pair
apply directly. -/
theorem hasDNE_of_choice_eta {axs : List (List Term × Term)}
    (hT : hol4TAx ∈ axs) (hImp : hol4ImpDefAx ∈ axs) (hAll : hol4AllDefAx ∈ axs)
    (hAnd : hol4AndDefAx ∈ axs) (hsel : hol4SelectAx ∈ axs) (_heta : hol4EtaAx ∈ axs) :
    HasDNE axs :=
  hasDNE_of_deriv_select (deriv_selectAx_of_hol4 hT hImp hAll hAnd hsel)

/-- Every theory containing `bool_defs.ot.art`'s 13 open axioms eliminates
double negation, with no synthetic axiom encoding. -/
theorem hasDNE_of_boolDefs {axs : List (List Term × Term)}
    (hsub : ∀ b, b ∈ BoolDefs.axioms → ([], b) ∈ axs) : HasDNE axs :=
  hasDNE_of_deriv_select (deriv_selectAx_of_hol4
    (hsub _ (by simp [BoolDefs.axioms]))
    (hsub _ (by simp [BoolDefs.axioms]))
    (hsub _ (by simp [BoolDefs.axioms]))
    (hsub _ (by simp [BoolDefs.axioms]))
    (hsub _ (by simp [BoolDefs.axioms])))

/-- Unconditional Henkin completeness (`completeness_classes`) for any theory
containing the HOL4 `bool_defs.ot.art` axioms (with real HOL4 constant spellings). -/
theorem completeness_classes_boolDefs {axs : List (List Term × Term)}
    (hsub : ∀ b, b ∈ BoolDefs.axioms → ([], b) ∈ axs)
    (haxb : ∀ q, q ∈ axs → IsBool q.2 ∧ ∀ h, h ∈ q.1 → IsBool h)
    (haxc : ∀ q, q ∈ axs → CleanSeq q.1 q.2)
    {hs : List Term} {c : Term} (hc : IsBool c) (hb : ∀ h, h ∈ hs → IsBool h)
    (hcl : CleanSeq hs c)
    (hvalid : ∀ C : FClass,
      (∀ F, C.mem F → ∀ hs' c', (hs', c') ∈ axs → GSeqTrue F hs' c') →
      ∀ F, C.mem F → GSeqTrue F hs c) :
    Deriv axs hs c :=
  completeness_classes (hasDNE_of_boolDefs hsub) haxb haxc hc hb hcl hvalid

theorem selectAx_clean : CleanSeq selectAx.1 selectAx.2 := by
  refine ⟨?_, fun _ h => by cases h⟩
  simp [selectAx, impT, andT, apply2, semEqTerm, mkAbsT, mkAppT, tmT, idBool', selP, selX, selC,
    CleanTm, Term.typeOf, arrowAt, bin2, predTy, HolType.id]

/-- Completeness for theories with `SELECT_AX`: a clean sequent that holds
in every general model of the theory is derivable. For an inconsistent
theory this holds trivially; `SelectModel.exists_derivModel_of_sat` shows
a theory that some standard model satisfies is consistent and has general
models. -/
theorem completeness_select {axs : List (List Term × Term)} (hax : selectAx ∈ axs)
    {hs : List Term} {c : Term} (hc : IsBool c) (hb : ∀ h, h ∈ hs → IsBool h)
    (hcl : CleanSeq hs c) (hvalid : ∀ F, DerivModel axs F → GSeqTrue F hs c) :
    Deriv axs hs c :=
  completeness (hasDNE_of_select hax) hc hb hcl hvalid

/-- `completeness_classes` for theories with `SELECT_AX`. -/
theorem completeness_classes_select {axs : List (List Term × Term)} (hax : selectAx ∈ axs)
    (haxb : ∀ q, q ∈ axs → IsBool q.2 ∧ ∀ h, h ∈ q.1 → IsBool h)
    (haxc : ∀ q, q ∈ axs → CleanSeq q.1 q.2)
    {hs : List Term} {c : Term} (hc : IsBool c) (hb : ∀ h, h ∈ hs → IsBool h)
    (hcl : CleanSeq hs c)
    (hvalid : ∀ C : FClass,
      (∀ F, C.mem F → ∀ hs' c', (hs', c') ∈ axs → GSeqTrue F hs' c') →
      ∀ F, C.mem F → GSeqTrue F hs c) :
    Deriv axs hs c :=
  completeness_classes (hasDNE_of_select hax) haxb haxc hc hb hcl hvalid

end PanZk.HolMeta
