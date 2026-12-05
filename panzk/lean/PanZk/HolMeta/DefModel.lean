import PanZk.HolMeta.EndToEnd
import PanZk.HolMeta.TyVarsRef
import PanZk.HolMeta.Frame

/-!
A model of every constant definition.

`defModel B` is the standard model `B` with every constant whose provenance
is a definition `.def r` interpreted, at each type `T`, by the value of `r`
at the type instance that sends `r`'s type to `T`. The value of `r` is taken
in the model itself; `r`'s own defined constants have smaller right-hand
sides, so this is well-founded recursion on the size of `r`. A definition
that passed `defineConst`'s checks is closed, and its type variables are its
type's, so the instance is determined by `T`. Then the definition's sequent
holds in `defModel B` at every type instance and under every valuation.

Constants are keyed by provenance, which contains the right-hand side, so
two definitions of one name do not interfere, and a definition named `=`
does not touch primitive equality, which has provenance `.undef`.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-!
## Type instantiation and agreement
-/

/-- A well-typed term whose leaf and binder types' variables agree under two
substitutions has one instance under both. -/
theorem tmTySubst_agree {σ σ' : String → HolType} :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty →
    TyIn (fun n => σ n = σ' n) t → (∀ x, x ∈ Γ → tyVarsAll (fun n => σ n = σ' n) x) →
    tmTySubst σ t = tmTySubst σ' t
  | _, _, _, .bvar _ _ ty _ h, _, hΓ => by
    simp only [tmTySubst, tySubst_agree ty (hΓ ty (List.mem_of_getElem? h))]
  | _, _, _, .fvar _ _ ty _, hl, _ => by
    simp only [tmTySubst, tySubst_agree ty hl]
  | _, _, _, .const _ _ _ ty _, hl, _ => by
    simp only [tmTySubst, tySubst_agree ty hl]
  | _, _, _, .app _ _ _ dom cod iArr _ wf wa, hl, hΓ => by
    have hf := wt_tyVars _ wf hl.1 hΓ
    simp only [arrowAt, tyVarsAll, tyVarsAllList] at hf
    simp only [tmTySubst, tmTySubst_agree wf hl.1 hΓ, tmTySubst_agree wa hl.2 hΓ,
      tySubst_agree cod hf.2.1]
  | Γ, _, _, .abs _ _ bty cod iArr _ wb, hl, hΓ => by
    have hΓ' : ∀ x, x ∈ bty :: Γ → tyVarsAll (fun n => σ n = σ' n) x := by
      intro x hx
      cases hx with
      | head => exact hl.1
      | tail _ hx => exact hΓ x hx
    have hb := wt_tyVars _ wb hl.2 hΓ'
    have hty : tySubst σ (arrowAt iArr bty cod) = tySubst σ' (arrowAt iArr bty cod) := by
      rw [tySubst_arrow, tySubst_arrow, tySubst_agree bty hl.1, tySubst_agree cod hb]
    simp only [tmTySubst, tmTySubst_agree wb hl.2 hΓ', tySubst_agree bty hl.1, hty]

theorem tmTySubst_σ0 : (t : Term) → tmTySubst σ0 (eraseTm t) = eraseTm t
  | .mk _ (.const _ _ ty) => by simp only [eraseTm, eraseTKind, tmTySubst, tySubst_σ0]
  | .mk _ (.fvar _ ty) => by simp only [eraseTm, eraseTKind, tmTySubst, tySubst_σ0]
  | .mk _ (.bvar _ ty) => by simp only [eraseTm, eraseTKind, tmTySubst, tySubst_σ0]
  | .mk _ (.app f a ty) => by
    have hf := tmTySubst_σ0 f
    have ha := tmTySubst_σ0 a
    simp only [eraseTm, eraseTKind, tmTySubst, tySubst_σ0] at hf ha ⊢
    rw [hf, ha]
  | .mk _ (.abs bty body ty) => by
    have hb := tmTySubst_σ0 body
    simp only [eraseTm, eraseTKind, tmTySubst, tySubst_σ0] at hb ⊢
    rw [hb]

/-!
## Definitions below a size
-/

/-- Every defined constant of the term has a right-hand side smaller than `S`. -/
def DefsBelow (S : Nat) (t : Term) : Prop :=
  leafAll (fun _ p _ => ∀ r, p = CProv.def r → sizeOf r < S) (fun _ _ => True) (fun _ => True) t

theorem defsBelow_of_size : (t : Term) → (S : Nat) → sizeOf t ≤ S → DefsBelow S t
  | .mk i (.const n p ty), S, h => by
    intro r hp
    subst hp
    simp only [Term.mk.sizeOf_spec, TKind.const.sizeOf_spec, CProv.def.sizeOf_spec] at h
    omega
  | .mk _ (.fvar _ _), _, _ => trivial
  | .mk _ (.bvar _ _), _, _ => trivial
  | .mk i (.app f a ty), S, h => by
    simp only [Term.mk.sizeOf_spec, TKind.app.sizeOf_spec] at h
    exact ⟨defsBelow_of_size f S (by omega), defsBelow_of_size a S (by omega)⟩
  | .mk i (.abs bty body ty), S, h => by
    simp only [Term.mk.sizeOf_spec, TKind.abs.sizeOf_spec] at h
    exact ⟨trivial, defsBelow_of_size body S (by omega)⟩

theorem defsBelow_inst (σ : String → HolType) {S : Nat} :
    (t : Term) → DefsBelow S t → DefsBelow S (tmTySubst σ t)
  | .mk _ (.const _ _ _), h => h
  | .mk _ (.fvar _ _), h => h
  | .mk _ (.bvar _ _), h => h
  | .mk _ (.app f a _), h => ⟨defsBelow_inst σ f h.1, defsBelow_inst σ a h.2⟩
  | .mk _ (.abs _ body _), h => ⟨trivial, defsBelow_inst σ body h.2⟩

theorem closedTm_inst (σ : String → HolType) : (t : Term) → closedTm t → closedTm (tmTySubst σ t)
  | .mk _ (.const _ _ _), h => h
  | .mk _ (.fvar _ _), h => h
  | .mk _ (.bvar _ _), h => h
  | .mk _ (.app f a _), h => ⟨closedTm_inst σ f h.1, closedTm_inst σ a h.2⟩
  | .mk _ (.abs _ body _), h => ⟨trivial, closedTm_inst σ body h.2⟩

/-- A closed term's value does not depend on the free variables. -/
theorem denote_setFvar_closed (M : Model) (φ : (n : OTName) → (ty : HolType) → semTy M.var M.op ty) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) → closedTm t →
    (ρ : Env M.var M.op Γ) → denote (M.setFvar φ) ρ w = denote M ρ w
  | _, _, _, .bvar _ _ _ _ _, _, _ => rfl
  | _, _, _, .fvar _ _ _ _, h, _ => h.elim
  | _, _, _, .const _ _ _ _ _, _, _ => rfl
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, h, ρ => by
    simp only [denote]
    rw [denote_setFvar_closed M φ wf h.1 ρ, denote_setFvar_closed M φ wa h.2 ρ]
  | _, _, _, .abs _ _ bty _ _ _ wb, h, ρ => by
    simp only [denote]
    funext v
    exact denote_setFvar_closed M φ wb h.2 (envWith bty v ρ)

theorem denote_heq_of_eq (M : Model) {Γ : List HolType} {t t' : Term} {ty ty' : HolType}
    (ht : t = t') (hty : ty = ty') (w : Wt Γ t ty) (w' : Wt Γ t' ty') (ρ : Env M.var M.op Γ) :
    HEq (denote M ρ w) (denote M ρ w') := by
  subst ht hty
  exact heq_of_eq (denote_unique M w w' ρ)

/-!
## The model
-/

/-- `B` with every constant whose provenance is `.def r` given by `f r`. -/
def Model.withDefs (B : Model) (f : Term → (T : HolType) → semTy B.var B.op T) : Model where
  var := B.var
  op := B.op
  fvar := B.fvar
  const := fun n p T =>
    match p with
    | .def r => f r T
    | _ => B.const n p T
  eqStd := B.eqStd

theorem withDefs_agree (B : Model) (f g : Term → (T : HolType) → semTy B.var B.op T) (S : Nat)
    (hfg : ∀ r T, sizeOf r < S → f r T = g r T) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) → DefsBelow S t →
    (ρ : Env B.var B.op Γ) → denote (B.withDefs f) ρ w = denote (B.withDefs g) ρ w
  | _, _, _, .bvar _ _ _ _ _, _, _ => rfl
  | _, _, _, .fvar _ _ _ _, _, _ => rfl
  | _, _, _, .const _ _ p ty _, h, _ => by
    cases p
    · rfl
    · exact hfg _ ty (h _ rfl)
    · rfl
    · rfl
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, h, ρ => by
    simp only [denote]
    rw [withDefs_agree B f g S hfg wf h.1 ρ, withDefs_agree B f g S hfg wa h.2 ρ]
  | _, _, _, .abs _ _ bty _ _ _ wb, h, ρ => by
    simp only [denote]
    funext v
    exact withDefs_agree B f g S hfg wb h.2 (envWith bty v ρ)

/-- The value of a right-hand side at a type: its instance at a substitution
that sends its type there, in the model whose smaller definitions are
already interpreted. -/
noncomputable def dval (B : Model) (r : Term) (T : HolType) : semTy B.var B.op T :=
  if h : ∃ (ty0 : HolType) (σ : String → HolType), Nonempty (Wt [] r ty0) ∧ tySubst σ ty0 = T then
    cast (congrArg (semTy B.var B.op) (Classical.choose_spec (Classical.choose_spec h)).2)
      (denote (B.withDefs fun r' T' =>
          if _hr : sizeOf r' < sizeOf r then dval B r' T' else B.const ⟨[]⟩ .undef T')
        (Γ := []) ()
        (instWtR (Classical.choose (Classical.choose_spec h))
          (Classical.choice (Classical.choose_spec (Classical.choose_spec h)).1)))
  else B.const ⟨[]⟩ .undef T
termination_by sizeOf r

/-- The model of every constant definition over `B`. -/
noncomputable def defModel (B : Model) : Model := B.withDefs (dval B)

theorem dval_spec (B : Model) {r : Term} {ty0 : HolType} (w : Wt [] r ty0)
    (hcov : ∀ P, tyVarsAll P ty0 → TyIn P r) (σ : String → HolType) :
    HEq (dval B r (tySubst σ ty0)) (denote (defModel B) (Γ := []) () (instWtR σ w)) := by
  have hex : ∃ (ty1 : HolType) (σ1 : String → HolType),
      Nonempty (Wt [] r ty1) ∧ tySubst σ1 ty1 = tySubst σ ty0 := ⟨ty0, σ, ⟨w⟩, rfl⟩
  have key : ∀ (ty1 : HolType) (σ1 : String → HolType) (w1 : Wt [] r ty1)
      (he : tySubst σ1 ty1 = tySubst σ ty0),
      HEq (cast (congrArg (semTy B.var B.op) he)
        (denote (B.withDefs fun r' T' =>
            if _hr : sizeOf r' < sizeOf r then dval B r' T' else B.const ⟨[]⟩ .undef T')
          (Γ := []) () (instWtR σ1 w1)))
        (denote (defModel B) (Γ := []) () (instWtR σ w)) := by
    intro ty1 σ1 w1 he
    have h1 : ty1 = ty0 := wt_unique w1 w
    subst h1
    have hag := agree_of_tySubst ty1 he
    have htm : tmTySubst σ1 r = tmTySubst σ r :=
      tmTySubst_agree w (hcov _ hag) (fun _ hx => by cases hx)
    refine (cast_heq _ _).trans ?_
    rw [withDefs_agree B _ (dval B) (sizeOf r) (fun r' T' hr => dif_pos hr) (instWtR σ1 w1)
      (defsBelow_inst σ1 r (defsBelow_of_size r _ (Nat.le_refl _))) ()]
    exact denote_heq_of_eq (defModel B) htm he (instWtR σ1 w1) (instWtR σ w) ()
  rw [dval, dif_pos hex]
  exact key _ _ _ (Classical.choose_spec (Classical.choose_spec hex)).2

/-- On a non-instance type `T` (no `ty0` with `Wt [] r ty0` instantiates to `T`), `dval B r T`
explicitly falls back to `B.const ⟨[]⟩ .undef T` rather than evaluating `r`. -/
theorem dval_nonInstance_fallback (B : Model) {r : Term} {T : HolType}
    (h : ¬ ∃ (ty0 : HolType) (σ : String → HolType), Nonempty (Wt [] r ty0) ∧ tySubst σ ty0 = T) :
    dval B r T = B.const ⟨[]⟩ .undef T := by
  rw [dval, dite_eq_right h]

/-- If `r` has type `ty0` (`Wt [] r ty0`) and `T` is NOT a type instance of `ty0`, then
`dval B r T` hits the arbitrary fallback `B.const ⟨[]⟩ .undef T`. -/
theorem dval_eq_fallback_of_not_inst (B : Model) {r : Term} {ty0 T : HolType}
    (w : Wt [] r ty0) (hnot : ∀ σ : String → HolType, tySubst σ ty0 ≠ T) :
    dval B r T = B.const ⟨[]⟩ .undef T := by
  apply dval_nonInstance_fallback
  rintro ⟨ty1, σ, ⟨w1⟩, he⟩
  have hty : ty1 = ty0 := wt_unique w1 w
  subst hty
  exact hnot σ he

/-- Falsifier showing why `constTypeOk` / `InstAt` / `InstSigTm` checking is mathematically
necessary: for `idBool := λx:bool. x : bool → bool`, evaluating `dval` at the non-instance type
`bool` ignores the definition and takes arbitrary values (`True` vs `False`) depending on the
base model's fallback constant `⟨[]⟩`. -/
theorem nonInstance_dval_ignores_definition :
    let idBool : Term := .mk 0 (.abs (boolAt 0) (.mk 0 (.bvar 0 (boolAt 0))) (arrowAt 0 (boolAt 0) (boolAt 0)))
    ∃ (B₁ B₂ : Model),
      B₁.var = B₂.var ∧ B₁.op = B₂.op ∧
      (dval B₁ idBool (boolAt 0) : Prop) = True ∧
      (dval B₂ idBool (boolAt 0) : Prop) = False := by
  intro idBool
  have wId : Wt [] idBool (arrowAt 0 (boolAt 0) (boolAt 0)) :=
    Wt.abs [] (.mk 0 (.bvar 0 (boolAt 0))) (boolAt 0) (boolAt 0) 0 0
      (Wt.bvar [boolAt 0] 0 (boolAt 0) 0 rfl)
  have hnot : ∀ σ : String → HolType, tySubst σ (arrowAt 0 (boolAt 0) (boolAt 0)) ≠ boolAt 0 := by
    intro σ h
    simp [arrowAt, boolAt, tySubst, tySubstList, arrowName, boolName] at h
  let mkM (P : Prop) : Model :=
    { var := fun _ => PUnit
      op := fun _ _ _ => PUnit
      const := fun n p T =>
        if h : n = ⟨[]⟩ ∧ p = .undef ∧ T = boolAt 0 then
          cast (by rw [h.2.2]; rfl) P
        else
          match eqAt? (fun _ => PUnit) (fun _ _ _ => PUnit) n p T with
          | some v => v
          | none => Classical.choice (semTy_nonempty (fun _ => PUnit) (fun _ _ _ => PUnit)
              (fun _ => ⟨PUnit.unit⟩) (fun _ _ _ _ => ⟨PUnit.unit⟩) T)
      fvar := fun _ T => Classical.choice (semTy_nonempty (fun _ => PUnit) (fun _ _ _ => PUnit)
        (fun _ => ⟨PUnit.unit⟩) (fun _ _ _ _ => ⟨PUnit.unit⟩) T)
      eqStd := fun α i j k => by
        have hne : eqName ≠ ⟨[]⟩ := by decide
        simp only [hne, false_and, ↓reduceDIte, eqAt?_std]; rfl }
  refine ⟨mkM True, mkM False, rfl, rfl, ?_, ?_⟩
  · rw [dval_eq_fallback_of_not_inst (mkM True) wId hnot]
    simp [mkM]; rfl
  · rw [dval_eq_fallback_of_not_inst (mkM False) wId hnot]
    simp [mkM]; rfl

/-- The sequent of a constant definition. -/
def cdefSeq (name : OTName) (rhs : Term) : List Term × Term :=
  ([], semEqTerm (.mk 0 (.const name (.def (eraseTm rhs)) (eraseTy rhs.typeOf)))
    (eraseTm rhs) (eraseTy rhs.typeOf))

theorem defSeqs_cdef (name : OTName) (rhs : Term) :
    defSeqs (.cdef name rhs) = [cdefSeq name rhs] := rfl

/-- A definition's sequent holds in the model at every type instance and
under every valuation. -/
theorem cdef_holds_reindex (B : Model) (name : OTName) {rhs : Term} (hwf : CdefWF rhs)
    (σ : String → HolType) (φ : (n : OTName) → (ty : HolType) →
      semTy ((defModel B).reindex σ).var ((defModel B).reindex σ).op ty) :
    SeqTrue (((defModel B).reindex σ).setFvar φ) (cdefSeq name rhs).1 (cdefSeq name rhs).2 := by
  intro _
  obtain ⟨hcl, ⟨wR⟩, hcov⟩ := hwf
  refine (holds_semEq _).mpr ⟨Wt.const [] name (.def (eraseTm rhs)) (eraseTy rhs.typeOf) 0, wR, ?_⟩
  rw [denote_setFvar_closed _ φ wR hcl ()]
  have hl : HEq (denote (((defModel B).reindex σ).setFvar φ) (Γ := []) ()
      (Wt.const [] name (.def (eraseTm rhs)) (eraseTy rhs.typeOf) 0))
      (dval B (eraseTm rhs) (tySubst σ (eraseTy rhs.typeOf))) := cast_heq _ _
  have hr : HEq (denote (defModel B) (Γ := []) () (instWtR σ wR))
      (denote ((defModel B).reindex σ) (Γ := []) () wR) :=
    (heq_of_eq (denote_unique (defModel B) (Γ := []) _ _ ())).trans
      (denote_inst (defModel B) σ wR () () trivial)
  exact eq_of_heq (hl.trans ((dval_spec B wR hcov σ).trans hr))

theorem cdef_holds (B : Model) (name : OTName) {rhs : Term} (hwf : CdefWF rhs)
    (φ : (n : OTName) → (ty : HolType) → semTy (defModel B).var (defModel B).op ty) :
    SeqTrue ((defModel B).setFvar φ) (cdefSeq name rhs).1 (cdefSeq name rhs).2 := by
  intro _
  obtain ⟨hcl, ⟨wR⟩, hcov⟩ := hwf
  refine (holds_semEq _).mpr ⟨Wt.const [] name (.def (eraseTm rhs)) (eraseTy rhs.typeOf) 0, wR, ?_⟩
  rw [denote_setFvar_closed _ φ wR hcl ()]
  have hs := dval_spec B wR hcov σ0
  have hT : HEq (dval B (eraseTm rhs) (eraseTy rhs.typeOf))
      (dval B (eraseTm rhs) (tySubst σ0 (eraseTy rhs.typeOf))) := by
    rw [tySubst_σ0]
  have hl : HEq (denote ((defModel B).setFvar φ) (Γ := []) ()
      (Wt.const [] name (.def (eraseTm rhs)) (eraseTy rhs.typeOf) 0))
      (dval B (eraseTm rhs) (tySubst σ0 (eraseTy rhs.typeOf))) := hT
  exact eq_of_heq (hl.trans (hs.trans (denote_heq_of_eq (defModel B) (tmTySubst_σ0 rhs)
    (tySubst_σ0 _) _ wR ())))

/-- Every recorded definition is a constant definition that passed the
checks. -/
def CdefsOk (defs : List DefTag) : Prop :=
  ∀ d, d ∈ defs → ∃ name rhs, d = .cdef name rhs ∧ CdefWF rhs

theorem sat_defs (B : Model) {defs : List DefTag} (h : CdefsOk defs) :
    Sat (defs.flatMap defSeqs) (defModel B) := by
  refine ⟨?_, ?_⟩
  · intro φ q hq
    obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨name, rhs, rfl, hwf⟩ := h d hd
    rw [defSeqs_cdef, List.mem_singleton] at hq
    subst hq
    exact cdef_holds B name hwf φ
  · intro σ φ q hq
    obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨name, rhs, rfl, hwf⟩ := h d hd
    rw [defSeqs_cdef, List.mem_singleton] at hq
    subst hq
    exact cdef_holds_reindex B name hwf σ φ

theorem sat_append {A D : List (List Term × Term)} {M : Model} (hA : Sat A M) (hD : Sat D M) :
    Sat (A ++ D) M := by
  refine ⟨fun φ q hq => ?_, fun σ φ q hq => ?_⟩
  · cases List.mem_append.mp hq with
    | inl h => exact hA.1 φ q h
    | inr h => exact hD.1 φ q h
  · cases List.mem_append.mp hq with
    | inl h => exact hA.2 σ φ q h
    | inr h => exact hD.2 σ φ q h

/-- Every theorem an accepted article exports, when the theorem records only
constant definitions, holds in `defModel B` whenever the recorded axioms
hold in `defModel B` at every type instance. The definitions are
discharged; the axioms stay a hypothesis, as they must, since they are what
the article assumes. The hypothesis is about `defModel B`, not `B`: an axiom
that mentions a defined constant is judged with the constant's defined
value, so it can hold in `B` and fail in `defModel B`. -/
theorem checkText_defModel {text : String} {r : Report} (h : checkText text = .ok r)
    {th : Thm} (hth : th ∈ r.exports) (hcd : ∀ d, d ∈ th.defs → ∃ n rhs, d = .cdef n rhs)
    (B : Model) (hax : Sat (th.axioms.map axSeq) (defModel B)) :
    SeqTrue (defModel B) (th.hyps.map eraseTm) (eraseTm th.concl) := by
  obtain ⟨s, _, hok⟩ := checkText_exports_ok h th hth
  refine checkText_sat h hth (defModel B) (sat_append hax (sat_defs B ?_))
  intro d hd
  obtain ⟨n, rhs, rfl⟩ := hcd d hd
  exact ⟨n, rhs, rfl, (hok.defs _ hd).cdef_inv.2⟩

end PanZk.HolMeta
