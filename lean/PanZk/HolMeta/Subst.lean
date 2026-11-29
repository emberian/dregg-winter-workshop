import PanZk.HolMeta.TypeDef

/-!
Type instantiation, substitution for free variables, and closing a free
variable under a binder.

Each is a syntactic operation on terms and typing derivations, with a lemma
that says what the result denotes. Instantiating the type variables by `σ`
denotes what the original term denotes in the model reindexed by `σ`.
Substituting closed terms for free variables denotes what the original term
denotes when those variables take the values of the terms. Closing a free
variable denotes the original term with that variable bound to the new
binder's value.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-!
## Type instantiation
-/

def tmTySubst (σ : String → HolType) : Term → Term
  | .mk id (.const n p ty) => .mk id (.const n p (tySubst σ ty))
  | .mk id (.fvar n ty) => .mk id (.fvar n (tySubst σ ty))
  | .mk id (.bvar i ty) => .mk id (.bvar i (tySubst σ ty))
  | .mk id (.app f a ty) =>
    .mk id (.app (tmTySubst σ f) (tmTySubst σ a) (tySubst σ ty))
  | .mk id (.abs bty body ty) =>
    .mk id (.abs (tySubst σ bty) (tmTySubst σ body) (tySubst σ ty))

theorem tySubst_arrow (σ : String → HolType) (i : Nat) (a b : HolType) :
    tySubst σ (arrowAt i a b) = arrowAt i (tySubst σ a) (tySubst σ b) := by
  simp [arrowAt, tySubst, tySubstList]

theorem tySubst_bool (σ : String → HolType) (i : Nat) :
    tySubst σ (boolAt i) = boolAt i := by
  simp [boolAt, tySubst, tySubstList]

def instWt (σ : String → HolType) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty →
      Wt (Γ.map (tySubst σ)) (tmTySubst σ t) (tySubst σ ty)
  | _, _, _, .bvar _ i _ id h =>
    .bvar _ i _ id (by rw [List.getElem?_map, h]; rfl)
  | _, _, _, .fvar _ n _ id => .fvar _ n _ id
  | _, _, _, .const _ n p _ id => .const _ n p _ id
  | _, _, _, .app _ _ _ dom cod iArr id wf wa =>
    .app _ _ _ (tySubst σ dom) (tySubst σ cod) iArr id
      (wtCast (tySubst_arrow σ iArr dom cod) (instWt σ wf)) (instWt σ wa)
  | _, _, _, .abs _ _ bty cod iArr id wb =>
    wtCast (tySubst_arrow σ iArr bty cod).symm
      (termCast (by simp [tmTySubst, tySubst_arrow])
        (.abs _ _ (tySubst σ bty) (tySubst σ cod) iArr id (instWt σ wb)))

/-- The model that reads a type through `σ`: a type variable's carrier is the
carrier of its image, and a constant or variable at `ty` has the value the
original gives it at `ty` instantiated. -/
def Model.reindex (M : Model) (σ : String → HolType) : Model where
  var := varInst M.var M.op σ
  op := M.op
  const n p ty := cast (semTy_tySubst M.var M.op σ ty) (M.const n p (tySubst σ ty))
  fvar n ty := cast (semTy_tySubst M.var M.op σ ty) (M.fvar n (tySubst σ ty))
  eqStd α iArr iArrB iBool := by
    have hty : tySubst σ (arrowAt iArr α (arrowAt iArrB α (boolAt iBool))) =
        arrowAt iArr (tySubst σ α) (arrowAt iArrB (tySubst σ α) (boolAt iBool)) := by
      rw [tySubst_arrow, tySubst_arrow, tySubst_bool]
    have hc : HEq (M.const eqName .undef
          (tySubst σ (arrowAt iArr α (arrowAt iArrB α (boolAt iBool)))))
        (fun x y : semTy M.var M.op (tySubst σ α) => x = y) := by
      rw [hty, M.eqStd]
      exact HEq.rfl
    exact eq_of_heq ((cast_heq _ _).trans
      (hc.trans (heq_eqFn (semTy_tySubst M.var M.op σ α))))

def EnvInst {V : VarInterp} {O : OpInterp} (σ : String → HolType) :
    (Γ : List HolType) → Env V O (Γ.map (tySubst σ)) → Env (varInst V O σ) O Γ → Prop
  | [], _, _ => True
  | _ :: Γ, ρ, ρ' => HEq ρ.1 ρ'.1 ∧ EnvInst σ Γ ρ.2 ρ'.2

theorem envGet_inst {V : VarInterp} {O : OpInterp} (σ : String → HolType) :
    (Γ : List HolType) → (ρ : Env V O (Γ.map (tySubst σ))) →
    (ρ' : Env (varInst V O σ) O Γ) → EnvInst σ Γ ρ ρ' →
    (i : Nat) → (ty : HolType) → (h : Γ[i]? = some ty) →
    (h' : (Γ.map (tySubst σ))[i]? = some (tySubst σ ty)) →
    HEq (envGet (Γ.map (tySubst σ)) ρ i (tySubst σ ty) h') (envGet Γ ρ' i ty h)
  | [], _, _, _, _, _, h, _ => by simp at h
  | a :: Γ, ρ, ρ', hρ, 0, ty, h, h' => by
    have hty : a = ty := by simpa using h
    subst hty
    exact hρ.1
  | _ :: Γ, ρ, ρ', hρ, i + 1, ty, h, h' =>
    envGet_inst σ Γ ρ.2 ρ'.2 hρ.2 i ty (List.getElem?_cons_succ ▸ h)
      (List.getElem?_cons_succ ▸ h')

/-- `⟦t[σ]⟧` in `M` is `⟦t⟧` in `M` reindexed by `σ`. -/
theorem denote_inst (M : Model) (σ : String → HolType) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) →
    (ρ : Env M.var M.op (Γ.map (tySubst σ))) →
    (ρ' : Env (varInst M.var M.op σ) M.op Γ) → EnvInst σ Γ ρ ρ' →
    HEq (denote M ρ (instWt σ w)) (denote (M.reindex σ) ρ' w)
  | Γ, _, _, .bvar _ i ty _ h, ρ, ρ', hρ => envGet_inst σ Γ ρ ρ' hρ i ty h _
  | _, _, _, .fvar _ _ _ _, _, _, _ => (cast_heq _ _).symm
  | _, _, _, .const _ _ _ _ _, _, _, _ => (cast_heq _ _).symm
  | _, _, _, .app _ _ _ dom cod iArr _ wf wa, ρ, ρ', hρ => by
    have hf := denote_inst M σ wf ρ ρ' hρ
    have ha := denote_inst M σ wa ρ ρ' hρ
    simp only [instWt, denote]
    rw [denote_wtCast]
    exact heq_app (semTy_tySubst M.var M.op σ dom) (semTy_tySubst M.var M.op σ cod)
      ((cast_heq _ _).trans hf) ha
  | _, _, _, .abs _ _ bty cod iArr _ wb, ρ, ρ', hρ => by
    simp only [instWt]
    rw [denote_wtCast]
    refine (cast_heq _ _).trans ?_
    rw [denote_termCast]
    simp only [denote]
    exact heq_fun (semTy_tySubst M.var M.op σ bty) (semTy_tySubst M.var M.op σ cod)
      fun v v' hv => denote_inst M σ wb (envWith _ v ρ) (envWith bty v' ρ') ⟨hv, hρ⟩

/-- A closed boolean term instantiated by `σ` holds in `M` exactly when the
term holds in `M` reindexed by `σ`. -/
theorem holds_inst (M : Model) (σ : String → HolType) {t : Term} {i : Nat}
    (w : Wt [] t (boolAt i)) :
    holds M (wtCast (tySubst_bool σ i) (instWt σ w)) () = holds (M.reindex σ) w () := by
  unfold holds
  erw [denote_wtCast]
  exact eq_of_heq ((cast_heq _ _).trans (denote_inst M σ w () () trivial))

end PanZk.HolMeta
