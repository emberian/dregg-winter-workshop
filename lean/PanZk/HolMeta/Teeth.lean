import PanZk.HolMeta.Deriv

/-!
Teeth for the side conditions of `eqMp` and `absThm`.

Each is a sequent that the checker derives only with the side condition
switched off (`PanZk.OpenTheory.badEqMp` with `weakEqMp`, `badAbs` with
`weakAbs`), and a standard model in which that sequent is false.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-- `M` with one constant instance set to `v`. -/
noncomputable def Model.setConst (M : Model) (n₀ : OTName) (hne : n₀ ≠ eqName)
    (p₀ : CProv) (ty₀ : HolType) (v : semTy M.var M.op ty₀) : Model where
  var := M.var
  op := M.op
  fvar := M.fvar
  const := fun n prov ty =>
    if h : n = n₀ ∧ prov = p₀ ∧ ty = ty₀ then cast (congrArg (semTy M.var M.op) h.2.2.symm) v
    else M.const n prov ty
  eqStd := fun α iArr iArrB iBool => by
    have hnot : ¬ (eqName = n₀ ∧ CProv.undef = p₀ ∧
        arrowAt iArr α (arrowAt iArrB α (boolAt iBool)) = ty₀) := fun hc => hne hc.1.symm
    rw [dite_eq_right hnot]
    exact M.eqStd α iArr iArrB iBool

theorem setConst_same (M : Model) (n₀ : OTName) (hne : n₀ ≠ eqName)
    (p₀ : CProv) (ty₀ : HolType) (v : semTy M.var M.op ty₀) :
    (M.setConst n₀ hne p₀ ty₀ v).const n₀ p₀ ty₀ = v := by
  show (if h : n₀ = n₀ ∧ p₀ = p₀ ∧ ty₀ = ty₀ then
    cast (congrArg (semTy M.var M.op) h.2.2.symm) v else M.const n₀ p₀ ty₀) = v
  rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  rfl

theorem setConst_other (M : Model) (n₀ : OTName) (hne : n₀ ≠ eqName)
    (p₀ : CProv) (ty₀ : HolType) (v : semTy M.var M.op ty₀)
    (n : OTName) (prov : CProv) (ty : HolType)
    (h : ¬ (n = n₀ ∧ prov = p₀ ∧ ty = ty₀)) :
    (M.setConst n₀ hne p₀ ty₀ v).const n prov ty = M.const n prov ty :=
  dite_eq_right h

theorem fvUpdate_same {V : VarInterp} {O : OpInterp}
    (φ : (n : OTName) → (ty : HolType) → semTy V O ty)
    (name : OTName) (ty : HolType) (x : semTy V O ty) :
    fvUpdate φ name ty x name ty = x := by
  unfold fvUpdate
  rw [dite_eq_left ⟨rfl, rfl⟩]
  rfl

/-- A proposition as a `bool`-typed carrier. -/
def toBool {V : VarInterp} {O : OpInterp} {i : Nat} (p : Prop) : semTy V O (boolAt i) := p

def cF : Term := .mk 0 (.const ⟨["F"]⟩ .undef (boolAt 0))

def cT : Term := .mk 0 (.const ⟨["T"]⟩ .undef (boolAt 0))

theorem name_F_ne_eq : (⟨["F"]⟩ : OTName) ≠ eqName := by decide

theorem name_T_ne_eq : (⟨["T"]⟩ : OTName) ≠ eqName := by decide

/-- `F` true and `T` false. -/
noncomputable def ftModel : Model :=
  (unitModel.setConst ⟨["F"]⟩ name_F_ne_eq .undef (boolAt 0) (toBool True)).setConst
    ⟨["T"]⟩ name_T_ne_eq .undef (boolAt 0) (toBool False)

/-- `F ⊢ T` is the sequent `weakEqMp` exports from `badEqMp`. It is false in
a standard model, so the alpha side-condition of `eqMp` is needed. -/
theorem eqMp_needs_alpha : ¬ ∀ M : Model, SeqTrue M [cF] cT := by
  intro hall
  have hF : Holds ftModel cF := by
    refine ⟨Wt.const [] _ _ _ 0, ?_⟩
    show asProp (ftModel.const ⟨["F"]⟩ .undef (boolAt 0))
    unfold ftModel
    rw [setConst_other _ ⟨["T"]⟩ _ _ _ _ ⟨["F"]⟩ _ _ (fun h => absurd h.1 (by decide)),
      setConst_same]
    exact trivial
  have hT := hall ftModel (by
    intro h hm
    cases hm with
    | head => exact hF
    | tail _ hm => cases hm)
  have hT' : asProp (ftModel.const ⟨["T"]⟩ .undef (boolAt 0)) :=
    (holds_of_wt ftModel (Wt.const [] ⟨["T"]⟩ .undef (boolAt 0) 0)).mp hT
  unfold ftModel at hT'
  rw [setConst_same] at hT'
  exact hT'

def xName : OTName := ⟨["x"]⟩

def vX : Term := .mk 0 (.fvar xName (boolAt 0))

def b0 : Term := .mk 0 (.bvar 0 (boolAt 0))

/-- `x = x`, and its closure `#0 = #0`. -/
def xEqX : Term := semEqTerm vX vX (boolAt 0)

/-- `x` true. -/
noncomputable def xModel : Model :=
  unitModel.setFvar (fvUpdate unitModel.fvar xName (boolAt 0) (toBool True))

def wtX : Wt [] vX (boolAt 0) := Wt.fvar [] xName (boolAt 0) 0

def wtB0 : Wt [boolAt 0] b0 (boolAt 0) := Wt.bvar [boolAt 0] 0 (boolAt 0) 0 rfl

theorem closeFv_vX : closeFv 0 xName (boolAt 0) vX = b0 := by
  simp [closeFv, vX, b0]

theorem closeFv_xEqX :
    closeFv 0 xName (boolAt 0) xEqX = semEqTerm b0 b0 (boolAt 0) := by
  simp [closeFv, xEqX, semEqTerm, vX, b0]

/-- `x ⊢ x = (x = x)` is derivable, and `x` is free in its hypothesis.
Abstracting `x` anyway gives `x ⊢ (λx. x) = (λx. x = x)`, the sequent
`weakAbs` derives from `badAbs`. It is false when `x` is true: the left side
is the identity and the right side is constantly true. -/
theorem absThm_needs_free :
    Deriv [] [vX] (semEqTerm vX xEqX (boolAt 0)) ∧
    ¬ fvFree xName (boolAt 0) vX ∧
    ¬ ∀ M : Model, SeqTrue M [vX]
      (semEqTerm (mkAbsT (boolAt 0) (closeFv 0 xName (boolAt 0) vX) (boolAt 0))
        (mkAbsT (boolAt 0) (closeFv 0 xName (boolAt 0) xEqX) (boolAt 0))
        (arrowAt 0 (boolAt 0) (boolAt 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Deriv.weaken _ [vX] _ (Deriv.deduct [vX] [] vX xEqX (Deriv.assume vX ⟨wtX⟩)
      (Deriv.refl vX (boolAt 0) ⟨wtX⟩)) ?_ ?_
    · intro h hm
      cases List.mem_append.mp hm with
      | inl hm => exact (List.mem_filter.mp hm).1
      | inr hm => exact absurd (List.mem_filter.mp hm).1 (by simp)
    · intro h hm
      cases hm with
      | head => exact ⟨wtX⟩
      | tail _ hm => cases hm
  · simp [fvFree, leafAll, vX]
  · intro hall
    rw [closeFv_vX, closeFv_xEqX] at hall
    have hx : Holds xModel vX := by
      refine ⟨wtX, ?_⟩
      show asProp (fvUpdate unitModel.fvar xName (boolAt 0) (toBool True) xName (boolAt 0))
      rw [fvUpdate_same]
      exact trivial
    obtain ⟨wl, wr, he⟩ := (holds_semEq xModel).mp (hall xModel (by
      intro h hm
      cases hm with
      | head => exact hx
      | tail _ hm => cases hm))
    rw [denote_unique xModel wl (Wt.abs [] b0 (boolAt 0) (boolAt 0) 0 0 wtB0) (),
      denote_unique xModel wr
        (Wt.abs [] _ (boolAt 0) (boolAt 0) 0 0 (wtSemEq wtB0 wtB0)) ()] at he
    have he' : (fun v : Prop => denote xModel (envWith (boolAt 0) (Γ := []) v ()) wtB0) =
        (fun v : Prop =>
          denote xModel (envWith (boolAt 0) (Γ := []) v ()) (wtSemEq wtB0 wtB0)) := he
    have hF := congrFun he' False
    erw [denote_semEq] at hF
    have hl : denote xModel (envWith (boolAt 0) (Γ := []) False ()) wtB0 = False := rfl
    exact (hl ▸ hF).mpr rfl

end PanZk.HolMeta
