import PanZk.HolMeta.SatClass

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

/-!
## Satisfying an axiom at every type instance

`c = d` at a type variable holds in a model where both are the one element
of that variable's carrier. Its instance at `bool` is derivable, and it is
false when `c` is true and `d` is false there. So a model of the axiom has
to satisfy its instances, which is the second clause of `Sat`.
-/

def tvA : HolType := .mk 0 (.var "a")

def cAt (ty : HolType) : Term := .mk 0 (.const ⟨["c"]⟩ .undef ty)

def dAt (ty : HolType) : Term := .mk 0 (.const ⟨["d"]⟩ .undef ty)

def cdAxiom : List Term × Term := ([], semEqTerm (cAt tvA) (dAt tvA) tvA)

def toBoolSubst : String → HolType := fun _ => boolAt 0

theorem name_c_ne_eq : (⟨["c"]⟩ : OTName) ≠ eqName := by decide

theorem name_d_ne_eq : (⟨["d"]⟩ : OTName) ≠ eqName := by decide

/-- `c` true and `d` false at `bool`. -/
noncomputable def cdModel : Model :=
  (unitModel.setConst ⟨["c"]⟩ name_c_ne_eq .undef (boolAt 0) (toBool True)).setConst
    ⟨["d"]⟩ name_d_ne_eq .undef (boolAt 0) (toBool False)

theorem sat_needs_instances :
    Deriv [cdAxiom] [] (semEqTerm (cAt (boolAt 0)) (dAt (boolAt 0)) (boolAt 0)) ∧
    (∀ φ, SeqTrue (cdModel.setFvar φ) cdAxiom.1 cdAxiom.2) ∧
    ¬ SeqTrue cdModel [] (semEqTerm (cAt (boolAt 0)) (dAt (boolAt 0)) (boolAt 0)) := by
  have wc : Wt [] (cAt tvA) tvA := Wt.const [] _ _ _ 0
  have wd : Wt [] (dAt tvA) tvA := Wt.const [] _ _ _ 0
  refine ⟨?_, ?_, ?_⟩
  · have hax : Deriv [cdAxiom] [] (semEqTerm (cAt tvA) (dAt tvA) tvA) :=
      Deriv.ax _ _ List.mem_cons_self ⟨wtSemEq wc wd⟩ (fun _ h => by cases h)
    have := Deriv.instTy _ _ toBoolSubst hax
    simpa [tmTySubst, semEqTerm, cAt, dAt, tvA, tySubst, tySubstList, toBoolSubst, arrowAt,
      boolAt] using this
  · intro φ _
    refine (holds_semEq _).mpr ⟨wc, wd, ?_⟩
    exact Subsingleton.elim (α := Unit) _ _
  · intro h
    obtain ⟨wl, wr, he⟩ := (holds_semEq cdModel).mp (h (fun _ hx => by cases hx))
    rw [denote_unique cdModel wl (Wt.const [] ⟨["c"]⟩ .undef (boolAt 0) 0) (),
      denote_unique cdModel wr (Wt.const [] ⟨["d"]⟩ .undef (boolAt 0) 0) ()] at he
    have he' : asProp (cdModel.const ⟨["c"]⟩ .undef (boolAt 0)) =
        asProp (cdModel.const ⟨["d"]⟩ .undef (boolAt 0)) := he
    unfold cdModel at he'
    rw [setConst_same, setConst_other _ ⟨["d"]⟩ _ _ _ _ ⟨["c"]⟩ _ _
      (fun h => absurd h.1 (by decide)), setConst_same] at he'
    exact (he'.mp trivial : False)

/-!
## A constant named `=` at a non-equality type

The sequent `= f g, = a k ⊢ f a = g k` is what `weakEq` derives from
`PanZk.OpenTheory.fakeEq`, with the two hypotheses' `=` at the types
`(bool → bool) → ((bool → bool) → bool) → bool` and
`bool → (bool → bool) → bool`. A standard model fixes `=` only at
`α → α → bool`. Here every constant at those two types is constantly true,
`f` is the identity, `a` is true and `g` is constantly false, so the
hypotheses hold and the conclusion says true equals false.
-/

def tB : HolType := boolAt 0

def tBB : HolType := arrowAt 0 tB tB

def tBBB : HolType := arrowAt 0 tBB tB

def tEq₁ : HolType := arrowAt 0 tBB (arrowAt 0 tBBB tB)

def tEq₂ : HolType := arrowAt 0 tB (arrowAt 0 tBB tB)

def vF : Term := .mk 0 (.fvar ⟨["f"]⟩ tBB)

def vG : Term := .mk 0 (.fvar ⟨["g"]⟩ tBBB)

def vA : Term := .mk 0 (.fvar ⟨["a"]⟩ tB)

def vK : Term := .mk 0 (.fvar ⟨["k"]⟩ tBB)

def fakeH₁ : Term :=
  mkAppT (mkAppT (.mk 0 (.const eqName .undef tEq₁)) vF (arrowAt 0 tBBB tB)) vG tB

def fakeH₂ : Term :=
  mkAppT (mkAppT (.mk 0 (.const eqName .undef tEq₂)) vA (arrowAt 0 tBB tB)) vK tB

theorem tEq₁_notEq (α : HolType) (i j k : Nat) :
    arrowAt i α (arrowAt j α (boolAt k)) ≠ tEq₁ := by
  intro h
  simp [tEq₁, tBB, tBBB, tB, arrowAt, boolAt] at h
  obtain ⟨_, h₁, _, h₂, _⟩ := h
  rw [h₁] at h₂
  simp at h₂

theorem tEq₂_notEq (α : HolType) (i j k : Nat) :
    arrowAt i α (arrowAt j α (boolAt k)) ≠ tEq₂ := by
  intro h
  simp [tEq₂, tBB, tB, arrowAt, boolAt] at h
  obtain ⟨_, h₁, _, h₂, _⟩ := h
  rw [h₁] at h₂
  simp at h₂

abbrev uSem (ty : HolType) : Type := semTy unitModel.var unitModel.op ty

def constTrue₁ : uSem tEq₁ := fun (_ : uSem tBB) (_ : uSem tBBB) => (True : Prop)

def constTrue₂ : uSem tEq₂ := fun (_ : uSem tB) (_ : uSem tBB) => (True : Prop)

def idBool : uSem tBB := fun (x : uSem tB) => x

def constFalse : uSem tBBB := fun (_ : uSem tBB) => (False : Prop)

noncomputable def fakeVal (n : OTName) (ty : HolType) : uSem ty :=
  if h : n = ⟨["f"]⟩ ∧ ty = tBB then cast (congrArg uSem h.2.symm) idBool
  else if h : n = ⟨["a"]⟩ ∧ ty = tB then cast (congrArg uSem h.2.symm) (toBool True)
  else if h : n = ⟨["g"]⟩ ∧ ty = tBBB then cast (congrArg uSem h.2.symm) constFalse
  else unitModel.fvar n ty

noncomputable def fakeConst (n : OTName) (p : CProv) (ty : HolType) : uSem ty :=
  if h : ty = tEq₁ then cast (congrArg uSem h.symm) constTrue₁
  else if h : ty = tEq₂ then cast (congrArg uSem h.symm) constTrue₂
  else unitModel.const n p ty

noncomputable def fakeModel : Model where
  var := unitModel.var
  op := unitModel.op
  fvar := fakeVal
  const := fakeConst
  eqStd := fun α i j k => by
    unfold fakeConst
    rw [dite_eq_right (tEq₁_notEq α i j k), dite_eq_right (tEq₂_notEq α i j k)]
    exact unitModel.eqStd α i j k

theorem tEq_ne : tEq₂ ≠ tEq₁ := by
  simp [tEq₁, tEq₂, tBB, tBBB, tB, arrowAt, boolAt]

theorem fakeConst_eq₁ (n : OTName) (p : CProv) : fakeConst n p tEq₁ = constTrue₁ := by
  unfold fakeConst
  rw [dite_eq_left rfl]
  rfl

theorem fakeConst_eq₂ (n : OTName) (p : CProv) : fakeConst n p tEq₂ = constTrue₂ := by
  unfold fakeConst
  rw [dite_eq_right tEq_ne, dite_eq_left rfl]
  rfl

theorem fakeVal_f : fakeVal ⟨["f"]⟩ tBB = idBool := by
  unfold fakeVal
  rw [dite_eq_left ⟨rfl, rfl⟩]
  rfl

theorem fakeVal_a : fakeVal ⟨["a"]⟩ tB = toBool True := by
  unfold fakeVal
  rw [dite_eq_right (fun h => absurd h.1 (by decide)), dite_eq_left ⟨rfl, rfl⟩]
  rfl

theorem fakeVal_g : fakeVal ⟨["g"]⟩ tBBB = constFalse := by
  unfold fakeVal
  rw [dite_eq_right (fun h => absurd h.1 (by decide)),
    dite_eq_right (fun h => absurd h.1 (by decide)), dite_eq_left ⟨rfl, rfl⟩]
  rfl

private def wtVarF : Wt [] vF tBB := Wt.fvar [] _ _ 0

def wtG : Wt [] vG tBBB := Wt.fvar [] _ _ 0

def wtA : Wt [] vA tB := Wt.fvar [] _ _ 0

def wtK : Wt [] vK tBB := Wt.fvar [] _ _ 0

private def wtH₁ : Wt [] fakeH₁ tB :=
  Wt.app [] _ vG tBBB tB 0 0
    (Wt.app [] _ vF tBB (arrowAt 0 tBBB tB) 0 0 (Wt.const [] _ _ _ 0) wtVarF) wtG

def wtH₂ : Wt [] fakeH₂ tB :=
  Wt.app [] _ vK tBB tB 0 0
    (Wt.app [] _ vA tB (arrowAt 0 tBB tB) 0 0 (Wt.const [] _ _ _ 0) wtA) wtK

/-- The sequent `weakEq` derives is false in a standard model, so the type
check in `destEq` is needed. -/
theorem appThm_needs_eq_type :
    ¬ ∀ M : Model, SeqTrue M [fakeH₁, fakeH₂]
      (semEqTerm (mkAppT vF vA tB) (mkAppT vG vK tB) tB) := by
  intro hall
  have h₁ : Holds fakeModel fakeH₁ := by
    refine ⟨wtH₁, ?_⟩
    show asProp ((fakeConst eqName .undef tEq₁ : uSem tBB → uSem tBBB → Prop)
      (fakeVal ⟨["f"]⟩ tBB) (fakeVal ⟨["g"]⟩ tBBB))
    rw [fakeConst_eq₁]
    exact trivial
  have h₂ : Holds fakeModel fakeH₂ := by
    refine ⟨wtH₂, ?_⟩
    show asProp ((fakeConst eqName .undef tEq₂ : uSem tB → uSem tBB → Prop)
      (fakeVal ⟨["a"]⟩ tB) (fakeVal ⟨["k"]⟩ tBB))
    rw [fakeConst_eq₂]
    exact trivial
  obtain ⟨wl, wr, he⟩ := (holds_semEq fakeModel).mp (hall fakeModel (by
    intro h hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    cases hm with
    | inl h' => exact h' ▸ h₁
    | inr h' => exact h' ▸ h₂))
  rw [denote_unique fakeModel wl (Wt.app [] vF vA tB tB 0 0 wtVarF wtA) (),
    denote_unique fakeModel wr (Wt.app [] vG vK tBB tB 0 0 wtG wtK) ()] at he
  have he' : asProp ((fakeVal ⟨["f"]⟩ tBB : uSem tB → uSem tB) (fakeVal ⟨["a"]⟩ tB)) =
      asProp ((fakeVal ⟨["g"]⟩ tBBB : uSem tBB → uSem tB) (fakeVal ⟨["k"]⟩ tBB)) := he
  rw [fakeVal_f, fakeVal_a, fakeVal_g] at he'
  exact (he'.mp trivial : False)

end PanZk.HolMeta
