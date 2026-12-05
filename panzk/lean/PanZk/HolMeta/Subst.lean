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

/-!
## Weakening on the right

Appending to the outer end of the context does not move any index.
-/

def weakenR (Δ : List HolType) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty → Wt (Γ ++ Δ) t ty
  | _, _, _, .bvar _ i ty id h =>
    .bvar _ i ty id (by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
      exact h)
  | _, _, _, .fvar _ n ty id => .fvar _ n ty id
  | _, _, _, .const _ n p ty id => .const _ n p ty id
  | _, _, _, .app _ f a dom cod iArr id wf wa =>
    .app _ f a dom cod iArr id (weakenR Δ wf) (weakenR Δ wa)
  | _, _, _, .abs _ body bty cod iArr id wb =>
    .abs _ body bty cod iArr id (weakenR Δ wb)

theorem denote_weakenR (M : Model) (Δ : List HolType) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) →
    (ρ : Env M.var M.op Γ) → (δ : Env M.var M.op Δ) →
    denote M (envAppend ρ δ) (weakenR Δ w) = denote M ρ w
  | Γ, _, _, .bvar _ i ty _ h, ρ, δ => by
    simp only [weakenR, denote]
    exact (envGet_append_left Γ Δ ρ δ i ty (List.getElem?_eq_some_iff.mp h).1 _).trans
      (envGet_proof_irrel ρ _ _)
  | _, _, _, .fvar _ _ _ _, _, _ => rfl
  | _, _, _, .const _ _ _ _ _, _, _ => rfl
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, ρ, δ => by
    simp only [weakenR, denote]
    rw [denote_weakenR M Δ wf ρ δ, denote_weakenR M Δ wa ρ δ]
  | _, _, _, .abs _ _ bty _ _ _ wb, ρ, δ => by
    simp only [weakenR, denote]
    funext v
    exact denote_weakenR M Δ wb (envWith bty v ρ) δ

/-!
## Substitution for free variables

The replacements are closed, so nothing is captured under a binder.
-/

abbrev FvMap := (n : OTName) → (ty : HolType) → Option ((u : Term) × Wt [] u ty)

def fvSubst (θ : FvMap) : Term → Term
  | .mk id (.fvar n ty) =>
    match θ n ty with
    | some p => p.1
    | none => .mk id (.fvar n ty)
  | .mk id (.const n p ty) => .mk id (.const n p ty)
  | .mk id (.bvar i ty) => .mk id (.bvar i ty)
  | .mk id (.app f a ty) => .mk id (.app (fvSubst θ f) (fvSubst θ a) ty)
  | .mk id (.abs bty body ty) => .mk id (.abs bty (fvSubst θ body) ty)

def fvSubstWt (θ : FvMap) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty → Wt Γ (fvSubst θ t) ty
  | Γ, _, _, .fvar _ n ty id =>
    match h : θ n ty with
    | some p => termCast (by simp only [fvSubst, h]) (weakenR Γ p.2)
    | none => termCast (by simp only [fvSubst, h]) (Wt.fvar Γ n ty id)
  | _, _, _, .bvar _ i ty id h => .bvar _ i ty id h
  | _, _, _, .const _ n p ty id => .const _ n p ty id
  | _, _, _, .app _ _ _ dom cod iArr id wf wa =>
    .app _ _ _ dom cod iArr id (fvSubstWt θ wf) (fvSubstWt θ wa)
  | _, _, _, .abs _ _ bty cod iArr id wb =>
    .abs _ _ bty cod iArr id (fvSubstWt θ wb)

def Model.setFvar (M : Model) (φ : (n : OTName) → (ty : HolType) → semTy M.var M.op ty) :
    Model where
  var := M.var
  op := M.op
  const := M.const
  fvar := φ
  eqStd := M.eqStd

/-- The value of each variable after the substitution `θ`. -/
def fvVal (M : Model) (θ : FvMap) (n : OTName) (ty : HolType) : semTy M.var M.op ty :=
  match θ n ty with
  | some p => denote M (Γ := []) () p.2
  | none => M.fvar n ty

/-- `⟦t[θ]⟧` is `⟦t⟧` with each variable valued by the term `θ` gives it. -/
theorem denote_fvSubst (M : Model) (θ : FvMap) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) →
    (ρ : Env M.var M.op Γ) →
    denote M ρ (fvSubstWt θ w) = denote (M.setFvar (fvVal M θ)) ρ w
  | Γ, _, _, .fvar _ n ty _, ρ => by
    simp only [fvSubstWt]
    split
    · rename_i p h
      rw [denote_termCast]
      have hw := denote_weakenR M Γ p.2 () ρ
      simp only [envAppend_nil] at hw
      simp only [denote, Model.setFvar, fvVal, h]
      exact hw
    · rename_i h
      rw [denote_termCast]
      simp only [denote, Model.setFvar, fvVal, h]
  | _, _, _, .bvar _ _ _ _ _, _ => rfl
  | _, _, _, .const _ _ _ _ _, _ => rfl
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, ρ => by
    simp only [fvSubstWt, denote]
    rw [denote_fvSubst M θ wf ρ, denote_fvSubst M θ wa ρ]
  | _, _, _, .abs _ _ bty _ _ _ wb, ρ => by
    simp only [fvSubstWt, denote]
    funext v
    exact denote_fvSubst M θ wb (envWith bty v ρ)

/-!
## Closing a free variable

`closeFv k name ty` replaces the variable `name : ty` by the index `k`,
counted from where the term stands. At the top of a closed term that is the
binder `absThm` and `absTerm` add.
-/

noncomputable def closeFv (k : Nat) (name : OTName) (ty : HolType) : Term → Term
  | .mk id (.fvar n tty) =>
    if n = name ∧ tty = ty then .mk id (.bvar k ty) else .mk id (.fvar n tty)
  | .mk id (.const n p tty) => .mk id (.const n p tty)
  | .mk id (.bvar i tty) => .mk id (.bvar i tty)
  | .mk id (.app f a tty) => .mk id (.app (closeFv k name ty f) (closeFv k name ty a) tty)
  | .mk id (.abs bty body tty) => .mk id (.abs bty (closeFv (k + 1) name ty body) tty)

noncomputable def closeWt (name : OTName) (ty : HolType) :
    {Γ : List HolType} → {t : Term} → {τ : HolType} → Wt Γ t τ →
      Wt (Γ ++ [ty]) (closeFv Γ.length name ty t) τ
  | Γ, _, _, .fvar _ n tty id =>
    if h : n = name ∧ tty = ty then
      termCast (by simp only [closeFv, ite_eq_left h])
        (wtCast h.2.symm (Wt.bvar (Γ ++ [ty]) Γ.length ty id (get_length_self Γ ty [])))
    else
      termCast (by simp only [closeFv, ite_eq_right h]) (Wt.fvar (Γ ++ [ty]) n tty id)
  | _, _, _, .bvar _ i τ id h =>
    .bvar _ i τ id (by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
      exact h)
  | _, _, _, .const _ n p τ id => .const _ n p τ id
  | _, _, _, .app _ _ _ dom cod iArr id wf wa =>
    .app _ _ _ dom cod iArr id (closeWt name ty wf) (closeWt name ty wa)
  | _, _, _, .abs _ _ bty cod iArr id wb =>
    .abs _ _ bty cod iArr id (closeWt name ty wb)

/-- The valuation with `name : ty` set to `x`. -/
noncomputable def fvUpdate {V : VarInterp} {O : OpInterp}
    (φ : (n : OTName) → (ty : HolType) → semTy V O ty)
    (name : OTName) (ty : HolType) (x : semTy V O ty) :
    (n : OTName) → (ty' : HolType) → semTy V O ty' :=
  fun n ty' =>
    if h : n = name ∧ ty' = ty then cast (congrArg (semTy V O) h.2.symm) x else φ n ty'

/-- A term closed over `name : ty` denotes, with the new index bound to `x`,
what the term denotes when `name : ty` is `x`. -/
theorem denote_close (M : Model) (name : OTName) (ty : HolType)
    (x : semTy M.var M.op ty) :
    {Γ : List HolType} → {t : Term} → {τ : HolType} → (w : Wt Γ t τ) →
    (ρ : Env M.var M.op Γ) →
    denote M (envAppend ρ (envWith ty (Γ := []) x ())) (closeWt name ty w) =
      denote (M.setFvar (fvUpdate M.fvar name ty x)) ρ w
  | Γ, _, _, .fvar _ n tty _, ρ => by
    simp only [closeWt]
    split
    · rename_i h
      rw [denote_termCast, denote_wtCast]
      simp only [denote, Model.setFvar, fvUpdate, dite_eq_left h]
      rw [envGet_at_length Γ [] ty ρ x ()]
    · rename_i h
      rw [denote_termCast]
      simp only [denote, Model.setFvar, fvUpdate, dite_eq_right h]
  | Γ, _, _, .bvar _ i τ _ h, ρ => by
    simp only [closeWt, denote]
    exact (envGet_append_left Γ [ty] ρ (envWith ty (Γ := []) x ()) i τ
      (List.getElem?_eq_some_iff.mp h).1 _).trans (envGet_proof_irrel ρ _ _)
  | _, _, _, .const _ _ _ _ _, _ => rfl
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, ρ => by
    simp only [closeWt, denote]
    rw [denote_close M name ty x wf ρ, denote_close M name ty x wa ρ]
  | _, _, _, .abs _ _ bty _ _ _ wb, ρ => by
    simp only [closeWt, denote]
    funext v
    exact denote_close M name ty x wb (envWith bty v ρ)

end PanZk.HolMeta
