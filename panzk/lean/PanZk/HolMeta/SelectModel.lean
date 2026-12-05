import PanZk.HolMeta.Diaconescu
import PanZk.HolMeta.SatClass

/-!
The theory with `SELECT_AX` is consistent and has general models.

`denote_impT`: in a standard model, `p ⇒ q` as the lambda term of
`HolLogic` denotes the implication of the two propositions, through
`denote_andT` for conjunction. `selModel` interprets `@` at every type
`(α → bool) → α` as `Classical.epsilon` and every undefined operator as a
one-element type. `SELECT_AX` holds there under every valuation and at
every type instance (`selModel_sat`), so by soundness the theory proves no
falsity (`select_consistent`), and its maximal witnessed extension's term
model is a general model of it (`exists_derivModel_select`).

`completeness_select` holds for every theory containing `SELECT_AX`.
`exists_derivModel_of_sat` gives consistency and a general model for any
such theory that some standard model satisfies; for other theories,
consistency is not shown, and completeness about an inconsistent theory is
true for the trivial reason.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

theorem denote_tmT (M : Model) {Γ : List HolType} (ρ : Env M.var M.op Γ) :
    (denote M ρ (wtT Γ) : Prop) := by
  have h : (denote M ρ (wtT Γ) : Prop) =
      (denote M ρ (wtIdBool Γ) = denote M ρ (wtIdBool Γ)) := denote_semEq M _ _ ρ
  rw [h]

theorem denote_andT (M : Model) {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy) :
    (denote M (Γ := []) () (wtAndT wp wq) : Prop) ↔
      ((denote M (Γ := []) () wp : Prop) ∧ (denote M (Γ := []) () wq : Prop)) := by
  have h : (denote M (Γ := []) () (wtAndT wp wq) : Prop) =
      (denote M (Γ := []) () (Wt.abs [] (apply2 p q) bin2 bTy 0 0
          (wtApply2 (weakenR [bin2] (Γ := []) wp) (weakenR [bin2] (Γ := []) wq))) =
        denote M (Γ := []) () (Wt.abs [] (apply2 tmT tmT) bin2 bTy 0 0
          (wtApply2 (wtT [bin2]) (wtT [bin2])))) := denote_semEq M (Γ := []) _ _ ()
  rw [h]
  have key : ∀ {a b : Term} (wa : Wt [bin2] a bTy) (wb : Wt [bin2] b bTy)
      (v : semTy M.var M.op bin2),
      denote M (Γ := [bin2]) (v, ()) (wtApply2 wa wb) =
        v (denote M (Γ := [bin2]) (v, ()) wa) (denote M (Γ := [bin2]) (v, ()) wb) :=
    fun _ _ _ => rfl
  have ep : ∀ v : semTy M.var M.op bin2,
      denote M (Γ := [bin2]) (v, ()) (weakenR [bin2] (Γ := []) wp) = denote M (Γ := []) () wp :=
    fun v => denote_weakenR M [bin2] wp () (v, ())
  have eq' : ∀ v : semTy M.var M.op bin2,
      denote M (Γ := [bin2]) (v, ()) (weakenR [bin2] (Γ := []) wq) = denote M (Γ := []) () wq :=
    fun v => denote_weakenR M [bin2] wq () (v, ())
  have eT : ∀ v : semTy M.var M.op bin2,
      (denote M (Γ := [bin2]) (v, ()) (wtT [bin2]) : Prop) = True :=
    fun v => eq_true (denote_tmT M _)
  show ((fun v : semTy M.var M.op bin2 =>
      denote M (Γ := [bin2]) (v, ())
        (wtApply2 (weakenR [bin2] (Γ := []) wp) (weakenR [bin2] (Γ := []) wq))) =
      (fun v : semTy M.var M.op bin2 =>
        denote M (Γ := [bin2]) (v, ()) (wtApply2 (wtT [bin2]) (wtT [bin2])))) ↔ _
  simp only [key, ep, eq', eT]
  constructor
  · intro h
    have h₁ : (denote M (Γ := []) () wp : Prop) = True :=
      congrFun h (show semTy M.var M.op bin2 from fun a _ => a)
    have h₂ : (denote M (Γ := []) () wq : Prop) = True :=
      congrFun h (show semTy M.var M.op bin2 from fun _ b => b)
    exact ⟨of_eq_true h₁, of_eq_true h₂⟩
  · rintro ⟨hp, hq⟩
    funext v
    rw [eq_true hp, eq_true hq]

theorem denote_impT (M : Model) {p q : Term} (wp : Wt [] p bTy) (wq : Wt [] q bTy) :
    (denote M (Γ := []) () (wtImpT wp wq) : Prop) ↔
      ((denote M (Γ := []) () wp : Prop) → (denote M (Γ := []) () wq : Prop)) := by
  have h : (denote M (Γ := []) () (wtImpT wp wq) : Prop) =
      (denote M (Γ := []) () (wtAndT wp wq) = denote M (Γ := []) () wp) :=
    denote_semEq M (Γ := []) _ _ ()
  rw [h]
  constructor
  · intro he hp
    have : (denote M (Γ := []) () (wtAndT wp wq) : Prop) := Eq.mpr he hp
    exact ((denote_andT M wp wq).mp this).2
  · intro hi
    exact propext ⟨fun ha => ((denote_andT M wp wq).mp ha).1,
      fun hp => (denote_andT M wp wq).mpr ⟨hp, hi hp⟩⟩


/-!
## A model of `SELECT_AX`
-/

theorem semTy_sel_names (V : VarInterp) (O : OpInterp) (na nb nc : OTName) (α β : HolType)
    (i j k : Nat) (hna : na = arrowName) (hnb : nb = arrowName) (hnc : nc = boolName)
    (hab : α = β) :
    semTy V O (.mk i (.op na .undef [.mk j (.op nb .undef [α, .mk k (.op nc .undef [])]), β])) =
      ((semTy V O α → Prop) → semTy V O α) := by
  subst hna hnb hnc hab
  rfl

/-- Lean's choice, when the constant is `@` at a choice type. -/
noncomputable def selAt? (V : VarInterp) (O : OpInterp) (hne : ∀ t, Nonempty (semTy V O t))
    (n : OTName) (prov : CProv) : (ty : HolType) → Option (semTy V O ty)
  | .mk i (.op na .undef [.mk j (.op nb .undef [α, .mk k (.op nc .undef [])]), β]) =>
    if h : n = selName ∧ prov = .undef ∧ na = arrowName ∧ nb = arrowName ∧ nc = boolName ∧
        α = β then
      some ((semTy_sel_names V O na nb nc α β i j k h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        h.2.2.2.2.2).symm ▸ fun P => @Classical.epsilon _ (hne α) P)
    else none
  | _ => none

theorem selAt?_std (V : VarInterp) (O : OpInterp) (hne : ∀ t, Nonempty (semTy V O t))
    (α : HolType) (i j k : Nat) :
    selAt? V O hne selName .undef (arrowAt i (arrowAt j α (boolAt k)) α) =
      some (fun P => @Classical.epsilon _ (hne α) P) := by
  simp only [selAt?, arrowAt, boolAt]
  rfl

theorem selAt?_ne (V : VarInterp) (O : OpInterp) (hne : ∀ t, Nonempty (semTy V O t))
    {n : OTName} (hn : n ≠ selName) (prov : CProv) (ty : HolType) :
    selAt? V O hne n prov ty = none := by
  unfold selAt?
  split
  · exact dif_neg fun h => hn h.1
  · rfl

def selVar : VarInterp := fun _ => PUnit
def selOp : OpInterp := fun _ _ _ => PUnit

theorem selNe : ∀ t, Nonempty (semTy selVar selOp t) :=
  semTy_nonempty selVar selOp (fun _ => ⟨⟨⟩⟩) (fun _ _ _ _ => ⟨⟨⟩⟩)

noncomputable def selConst (n : OTName) (prov : CProv) (ty : HolType) : semTy selVar selOp ty :=
  match selAt? selVar selOp selNe n prov ty with
  | some s => s
  | none =>
    match eqAt? selVar selOp n prov ty with
    | some e => e
    | none => Classical.choice (selNe ty)

/-- Every carrier is built from one-element types, `Prop` and functions;
`@` is Lean's choice and `=` Lean's equality. -/
noncomputable def selModel : Model where
  var := selVar
  op := selOp
  const := selConst
  fvar _ ty := Classical.choice (selNe ty)
  eqStd α i j k := by
    have hn : eqName ≠ selName := by simp [eqName, selName]
    simp only [selConst, selAt?_ne _ _ _ hn, eqAt?_std]
    rfl

theorem selModel_sel (α : HolType) :
    (selModel.const selName .undef (arrowAt 0 (arrowAt 0 α (boolAt 0)) α) :
      (semTy selVar selOp α → Prop) → semTy selVar selOp α) =
      fun P => @Classical.epsilon _ (selNe α) P := by
  show selConst _ _ _ = _
  simp only [selConst, selAt?_std]
  rfl

/-- `SELECT_AX` holds in a model whose `@` at the variable's type picks a
witness of every inhabited predicate. -/
theorem selectAx_true (N : Model)
    (hc : ∀ (P : semTy N.var N.op tyA → Prop) x, P x →
      P ((N.const selName .undef (arrowAt 0 (predTy tyA) tyA) :
        (semTy N.var N.op tyA → Prop) → semTy N.var N.op tyA) P)) :
    SeqTrue N [] selectAx.2 := by
  intro _
  refine ⟨wtSelectAx, ?_⟩
  show (denote N (Γ := []) () wtSelectAx : Prop)
  rw [show (denote N (Γ := []) () wtSelectAx : Prop) ↔ _ from denote_impT N _ _]
  exact hc _ _

theorem selModel_sat : Sat [selectAx] selModel := by
  refine ⟨fun φ q hq => ?_, fun σ φ q hq => ?_⟩
  · rw [List.mem_singleton] at hq
    subst hq
    refine selectAx_true _ fun P x hx => ?_
    show P ((selModel.const selName .undef (arrowAt 0 (arrowAt 0 tyA (boolAt 0)) tyA) :
      (semTy selVar selOp tyA → Prop) → semTy selVar selOp tyA) P)
    rw [selModel_sel]
    exact Classical.epsilon_spec ⟨x, hx⟩
  · rw [List.mem_singleton] at hq
    subst hq
    refine selectAx_true _ fun P x hx => ?_
    have e : ((selModel.reindex σ).const selName .undef (arrowAt 0 (predTy tyA) tyA) :
        (semTy selVar selOp (σ "a") → Prop) → semTy selVar selOp (σ "a")) =
        fun P => @Classical.epsilon _ (selNe (σ "a")) P := by
      show cast (semTy_tySubst selModel.var selModel.op σ (arrowAt 0 (predTy tyA) tyA))
        (selModel.const selName .undef (tySubst σ (arrowAt 0 (predTy tyA) tyA))) = _
      exact eq_of_heq ((cast_heq _ _).trans (heq_of_eq (selModel_sel (σ "a"))))
    show P (((selModel.reindex σ).const selName .undef (arrowAt 0 (predTy tyA) tyA) :
      (semTy selVar selOp (σ "a") → Prop) → semTy selVar selOp (σ "a")) P)
    rw [e]
    exact Classical.epsilon_spec ⟨x, hx⟩

/-- A theory that some standard model satisfies is consistent. -/
theorem consistent_of_sat {axs : List (List Term × Term)} {M : Model} (h : Sat axs M) :
    Consistent axs (fun _ => False) := by
  intro ⟨hs, hh, d⟩
  have hnil : hs = [] := by
    cases hs with
    | nil => rfl
    | cons x _ => exact (hh x List.mem_cons_self).elim
  subst hnil
  exact tmF_false M (deriv_sound_sat d M h (fun _ hx => by cases hx))

/-- A consistent theory containing `SELECT_AX` has a general model: the term
model of a maximal witnessed extension. -/
theorem exists_derivModel_of_consistent {axs : List (List Term × Term)} (hax : selectAx ∈ axs)
    (hcon : Consistent axs (fun _ => False)) : ∃ F, DerivModel axs F := by
  obtain ⟨M, hcon', _, hmax, hW⟩ := exists_witnessed (N := 0)
    (hasDNE_of_select hax) (fun _ h => h.elim) hcon
  exact ⟨termFrame hcon' hmax, term_derivModel (N := 0) hcon' hmax hW⟩

/-- A theory containing `SELECT_AX` that some standard model satisfies is
consistent and has a general model, so `completeness_select` is not about
an empty class of models for it. -/
theorem exists_derivModel_of_sat {axs : List (List Term × Term)} (hax : selectAx ∈ axs)
    {M : Model} (h : Sat axs M) : Consistent axs (fun _ => False) ∧ ∃ F, DerivModel axs F :=
  ⟨consistent_of_sat h, exists_derivModel_of_consistent hax (consistent_of_sat h)⟩

/-- Any standard model whose `@` constant at every choice type `(α → bool) → α` is
`Classical.epsilon` satisfies `SELECT_AX` at every type instance (`Sat [selectAx] M`).
In particular, every `StdBase M` (including `tdModel holBase V` and `linkModel D V`) satisfies
`Sat [selectAx] M`. -/
theorem selectAx_sat_of_eps {M : Model}
    (hSel : ∀ α, ∃ inst : Nonempty (semTy M.var M.op α),
      HEq (M.const selName .undef (arrowAt 0 (arrowAt 0 α (boolAt 0)) α))
        (fun P => @Classical.epsilon _ inst P)) :
    Sat [selectAx] M := by
  refine ⟨fun φ q hq => ?_, fun σ φ q hq => ?_⟩
  · rw [List.mem_singleton] at hq
    subst hq
    obtain ⟨inst, hs⟩ := hSel tyA
    refine selectAx_true _ fun P x hx => ?_
    have e : (M.const selName .undef (arrowAt 0 (predTy tyA) tyA) :
        (semTy M.var M.op tyA → Prop) → semTy M.var M.op tyA) =
        fun P => @Classical.epsilon _ inst P := eq_of_heq hs
    show P (((M.setFvar φ).const selName .undef (arrowAt 0 (predTy tyA) tyA) :
      (semTy M.var M.op tyA → Prop) → semTy M.var M.op tyA) P)
    change P ((M.const selName .undef (arrowAt 0 (predTy tyA) tyA) :
      (semTy M.var M.op tyA → Prop) → semTy M.var M.op tyA) P)
    rw [e]
    exact Classical.epsilon_spec ⟨x, hx⟩
  · rw [List.mem_singleton] at hq
    subst hq
    obtain ⟨inst, hs⟩ := hSel (σ "a")
    refine selectAx_true _ fun P x hx => ?_
    have e : ((M.reindex σ).const selName .undef (arrowAt 0 (predTy tyA) tyA) :
        (semTy M.var M.op (σ "a") → Prop) → semTy M.var M.op (σ "a")) =
        fun P => @Classical.epsilon _ inst P := by
      show cast (semTy_tySubst M.var M.op σ (arrowAt 0 (predTy tyA) tyA))
        (M.const selName .undef (tySubst σ (arrowAt 0 (predTy tyA) tyA))) = _
      exact eq_of_heq ((cast_heq _ _).trans hs)
    show P ((((M.reindex σ).setFvar φ).const selName .undef (arrowAt 0 (predTy tyA) tyA) :
      (semTy M.var M.op (σ "a") → Prop) → semTy M.var M.op (σ "a")) P)
    change P (((M.reindex σ).const selName .undef (arrowAt 0 (predTy tyA) tyA) :
      (semTy M.var M.op (σ "a") → Prop) → semTy M.var M.op (σ "a")) P)
    rw [e]
    exact Classical.epsilon_spec ⟨x, hx⟩

/-- The theory with `SELECT_AX` is consistent. -/
theorem select_consistent : Consistent [selectAx] (fun _ => False) :=
  consistent_of_sat selModel_sat

/-- The theory with `SELECT_AX` has a general model. -/
theorem exists_derivModel_select : ∃ F, DerivModel [selectAx] F :=
  exists_derivModel_of_consistent List.mem_cons_self select_consistent

end PanZk.HolMeta
