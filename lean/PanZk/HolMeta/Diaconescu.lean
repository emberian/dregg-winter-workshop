import PanZk.HolMeta.HolLogic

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

theorem tmTySubst_semEq (σ : String → HolType) (l r : Term) (α : HolType) :
    tmTySubst σ (semEqTerm l r α) = semEqTerm (tmTySubst σ l) (tmTySubst σ r) (tySubst σ α) := by
  simp [semEqTerm, tmTySubst, tySubst_arrow, tySubst_bool]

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
boolean `a`. -/
theorem proves_select (hax : selectAx ∈ axs) {P a : Term} (wP : Wt [] P (predTy bTy))
    (wa : Wt [] a bTy) :
    Proves axs H (impT (mkAppT P a bTy) (mkAppT P (mkAppT (selC bTy) P bTy) bTy)) := by
  have d₀ : Deriv axs [] selectAx.2 :=
    Deriv.ax _ _ hax ⟨wtSelectAx⟩ (fun _ h => by cases h)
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
theorem proves_dU (hax : selectAx ∈ axs) {c : Term} (wc : Wt [] c bTy)
    (hc : ∀ z tz, fvFree z tz c) : Proves axs H (dD p c (dU p c)) := by
  have hcc : Proves axs H (dD p c c) :=
    proves_or_intro (wtSemEq wc wc) wp (fvFree_semEq _ (hc _ _) (hc _ _)) (dn_fresh p)
      (Or.inl rfl) (proves_refl wc)
  have hPc : Proves axs H (mkAppT (dP p c) c bTy) :=
    proves_eqMp (proves_sym (proves_dP_app wp wc hc wc (hc _ _))) hcc
  have hPu := proves_imp_elim (Wt.app [] _ _ bTy bTy 0 0 (wtDP wp wc) wc)
    (Wt.app [] _ _ bTy bTy 0 0 (wtDP wp wc) (wtDU wp wc))
    (proves_select hax (wtDP wp wc) wc) hPc
  exact proves_eqMp (proves_dP_app wp wc hc (wtDU wp wc) (fvFree_dU hc)) hPu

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

/-- Excluded middle. -/
theorem proves_em (hax : selectAx ∈ axs) :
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
    (proves_dU wp hax (wtT []) hT) ?_ (left (Or.inr rfl))
  refine proves_or_elim wuF wp wem (fvFree_semEq _ (fvFree_dU hF) (hF _ _)) (dn_fresh p)
    (proves_dU wp hax wtF hF) ?_ (left (Or.inr rfl))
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

end Diaconescu

/-- A theory with `SELECT_AX` eliminates double negation. -/
theorem hasDNE_of_select {axs : List (List Term × Term)} (hax : selectAx ∈ axs) :
    HasDNE axs := by
  intro H t ⟨wt⟩ hnn
  refine proves_or_elim wt (wtNeg wt) wt (dn_fresh t)
    (fvFree_semEq _ (dn_fresh t) (fvFree_tmF _ _)) (proves_em wt hax)
    (proves_assume ⟨wt⟩ (Or.inr rfl)) ?_
  exact proves_exFalso wt (proves_eqMp (hnn.mono fun _ hx => Or.inl hx)
    (proves_assume ⟨wtNeg wt⟩ (Or.inr rfl)))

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
