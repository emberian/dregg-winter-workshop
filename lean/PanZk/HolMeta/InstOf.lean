import PanZk.HolMeta.Erase
import PanZk.HolMeta.SatClass

/-!
Constants at instances of their generic types.

`genTyE` is the generic type of a constant on erased provenances, the
erased counterpart of the checker's `genPat`. `InstE` says a constant node's
type is an instance of it. The store keeps this for every interned constant
node, because `constTerm` checks it and every other way of making a
constant node makes one at an instance.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

mutual
theorem tySubst_agree {σ σ' : String → HolType} :
    (t : HolType) → tyVarsAll (fun n => σ n = σ' n) t → tySubst σ t = tySubst σ' t
  | .mk _ (.var _), h => h
  | .mk _ (.op _ _ args), h => by
    simp only [tySubst]
    rw [tySubstList_agree args h]

theorem tySubstList_agree {σ σ' : String → HolType} :
    (ts : List HolType) → tyVarsAllList (fun n => σ n = σ' n) ts →
      tySubstList σ ts = tySubstList σ' ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tySubstList]
    rw [tySubst_agree t h.1, tySubstList_agree ts h.2]
end

mutual
theorem agree_of_tySubst {σ σ' : String → HolType} :
    (t : HolType) → tySubst σ t = tySubst σ' t → tyVarsAll (fun n => σ n = σ' n) t
  | .mk _ (.var _), h => h
  | .mk _ (.op _ _ args), h => by
    simp only [tySubst, HolType.mk.injEq, TyKind.op.injEq, true_and] at h
    exact agree_of_tySubstList args h

theorem agree_of_tySubstList {σ σ' : String → HolType} :
    (ts : List HolType) → tySubstList σ ts = tySubstList σ' ts →
      tyVarsAllList (fun n => σ n = σ' n) ts
  | [], _ => trivial
  | t :: ts, h => by
    simp only [tySubstList, List.cons.injEq] at h
    exact ⟨agree_of_tySubst t h.1, agree_of_tySubstList ts h.2⟩
end

/-- The substitution that leaves every variable a variable. -/
def σ0 : String → HolType := fun n => .mk 0 (.var n)

mutual
theorem tySubst_σ0 : (t : HolType) → tySubst σ0 (eraseTy t) = eraseTy t
  | .mk _ (.var _) => rfl
  | .mk _ (.op _ _ args) => by
    simp only [eraseTy, eraseTyKind, tySubst]
    rw [tySubstList_σ0 args]

theorem tySubstList_σ0 : (ts : List HolType) → tySubstList σ0 (eraseTyList ts) = eraseTyList ts
  | [] => rfl
  | t :: ts => by
    simp only [eraseTyList, tySubstList]
    rw [tySubst_σ0 t, tySubstList_σ0 ts]
end


/-- Every type variable in the type of a constant, a free variable or a
binder of the term satisfies `P`. The annotation on a bound index is not
covered; in a closed well-typed term it is a binder's type. -/
def TyIn (P : String → Prop) (t : Term) : Prop :=
  leafAll (fun _ _ ty => tyVarsAll P ty) (fun _ ty => tyVarsAll P ty) (tyVarsAll P) t

/-- What `defineConst` checks about its right-hand side, on the erased term:
it is closed and well typed, and the type variables of its constants, free
variables and binders are among its type's. -/
def CdefWF (rhs : Term) : Prop :=
  closedTm (eraseTm rhs) ∧ Nonempty (Wt [] (eraseTm rhs) (eraseTy rhs.typeOf)) ∧
    ∀ P : String → Prop, tyVarsAll P (eraseTy rhs.typeOf) → TyIn P (eraseTm rhs)

/-- What `defineTypeOp` checks about its predicate, on the erased term: it is
closed, a well-typed predicate on its representing type, and its type variables,
and so its representing type's, are among the listed ones. -/
def TdefWF (pred : Term) (vs : List String) : Prop :=
  closedTm (eraseTm pred) ∧
  Nonempty (Wt [] (eraseTm pred) (arrowAt 0 (firstArg (eraseTm pred).typeOf) (boolAt 0))) ∧
    TyIn (fun v => v ∈ vs) (eraseTm pred) ∧
    tyVarsAll (fun v => v ∈ vs) (firstArg (eraseTm pred).typeOf)

/-- The generic type of a constant, on erased provenances. -/
def genTyE (name : OTName) : CProv → Option HolType
  | .def r => some r.typeOf
  | .abs tname tprov =>
    match tprov with
    | .def p vs =>
      some (arrowAt 0 (firstArg p.typeOf) (.mk 0 (.op tname (.def p vs) (tvars vs))))
    | .undef => none
  | .rep tname tprov =>
    match tprov with
    | .def p vs =>
      some (arrowAt 0 (.mk 0 (.op tname (.def p vs) (tvars vs))) (firstArg p.typeOf))
    | .undef => none
  | .undef => primPat name

/-- The type is an instance of the constant's generic type, when it has one. -/
def InstE (name : OTName) (prov : CProv) (ty : HolType) : Prop :=
  match genTyE name prov with
  | some g => ∃ σ, tySubst σ g = ty
  | none => True

/-- Every constant of an erased term is at an instance of its generic type. -/
def AllInst (t : Term) : Prop :=
  leafAll (fun n p ty => InstE n p ty) (fun _ _ => True) (fun _ => True) t

theorem typeOf_erase (t : Term) : (eraseTm t).typeOf = eraseTy t.typeOf := by
  obtain ⟨_, k⟩ := t
  cases k <;> rfl

theorem firstArg_erase (t : HolType) : firstArg (eraseTy t) = eraseTy (firstArg t) := by
  obtain ⟨i, k⟩ := t
  cases k with
  | var _ => rfl
  | op n p args =>
    cases args with
    | nil => rfl
    | cons a _ => rfl

theorem tvars_eq (vs : List String) : vs.map patVar = tvars vs := rfl

theorem eraseTyList_tvars : (vs : List String) → eraseTyList (tvars vs) = tvars vs
  | [] => rfl
  | v :: vs => by
    have ih := eraseTyList_tvars vs
    simp only [tvars, List.map, eraseTyList] at ih ⊢
    rw [ih]
    rfl

/-- The table's types are erased already. -/
theorem primPat_erase (name : OTName) : (primPat name).map eraseTy = primPat name := by
  unfold primPat
  repeat' (first | split | rfl)
  all_goals simp [eraseTy, eraseTyKind, eraseTyProv, eraseTyList, patArrow, patBool, patVar]

theorem genPat_erase (name : OTName) (prov : CProv) :
    (genPat name prov).map eraseTy = genTyE name (eraseCProv prov) := by
  cases prov
  · simp only [genPat, genTyE, eraseCProv]
    exact primPat_erase name
  · simp [genPat, genTyE, eraseCProv, typeOf_erase]
  · rename_i tname tprov
    cases tprov
    · rfl
    · simp [genPat, genTyE, eraseCProv, eraseTyProv, patArrow, eraseTy, eraseTyKind, eraseTyList,
        arrowAt, ← firstArg_erase, typeOf_erase, tvars_eq, eraseTyList_tvars]
  · rename_i tname tprov
    cases tprov
    · rfl
    · simp [genPat, genTyE, eraseCProv, eraseTyProv, patArrow, eraseTy, eraseTyKind, eraseTyList,
        arrowAt, ← firstArg_erase, typeOf_erase, tvars_eq, eraseTyList_tvars]

theorem instE_def (name : OTName) (rhs : Term) :
    InstE name (eraseCProv (.def rhs)) (eraseTy rhs.typeOf) :=
  ⟨σ0, by
    show tySubst σ0 (eraseTm rhs).typeOf = _
    rw [typeOf_erase, tySubst_σ0]⟩

/-- An instance of an instance is an instance. -/
theorem InstE.inst {name : OTName} {prov : CProv} {ty : HolType} (h : InstE name prov ty)
    (σ : String → HolType) : InstE name prov (tySubst σ ty) := by
  unfold InstE at h ⊢
  split at h
  · obtain ⟨τ, hτ⟩ := h
    exact ⟨tyComp τ σ, by rw [← hτ, tySubst_comp]⟩
  · trivial

end PanZk.HolMeta
