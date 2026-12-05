import PanZk.HolMeta.TypeDefModel

/-!
Coherence of the model of definitions.

The instance of a term by `σ`, in the model at a carrier assignment `V₁`,
has the value the term has at the assignment that sends each variable to
the carrier of its image under `σ`. That is what makes a type definition's
predicate, instantiated, mean what it means at the instance carriers, which
the definition's second theorem needs.

It is proved for terms whose constants are at instances of their generic
types and whose constant definitions are well formed at every depth
(`DOk`). Every erased interned term is such a term.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-- What `defineConst` checks, on an erased right-hand side. -/
def CdefE (r : Term) : Prop :=
  closedTm r ∧ Nonempty (Wt [] r r.typeOf) ∧ ∀ P : String → Prop, tyVarsAll P r.typeOf → TyIn P r

theorem cdefE_of_wf {rhs : Term} (h : CdefWF rhs) : CdefE (eraseTm rhs) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁, ?_, ?_⟩
  · rw [typeOf_erase]
    exact h₂
  · rw [typeOf_erase]
    exact h₃

mutual
/-- Every constant is at an instance of its generic type, and every constant
definition inside, at any depth, is well formed. -/
def DOk : Term → Prop
  | .mk _ (.const n p ty) => InstE n p ty ∧ DOkCP p
  | .mk _ (.fvar _ _) => True
  | .mk _ (.bvar _ _) => True
  | .mk _ (.app f a _) => DOk f ∧ DOk a
  | .mk _ (.abs _ b _) => DOk b

def DOkCP : CProv → Prop
  | .def r => CdefE r ∧ DOk r
  | .undef => True
  | .abs _ _ => True
  | .rep _ _ => True
end

/-- Every erased interned term is deeply well formed. -/
theorem dOk_of_image {s : Store} (hs : StoreOk s) : ∀ (N : Nat) (t : Term), sizeOf t ≤ N →
    tmImage s t → DOk (eraseTm t)
  | 0, t, h, _ => by cases t; simp at h
  | N + 1, .mk i k, h, ht => by
    have hn := hs.tmOk _ ht
    cases k with
    | const n p ty =>
      simp only [Term.kind, TmNodeOk] at hn
      simp only [eraseTm, eraseTKind, DOk]
      refine ⟨hn.2.2, ?_⟩
      cases p with
      | undef => trivial
      | abs _ _ => trivial
      | rep _ _ => trivial
      | «def» r =>
        simp only [eraseCProv, DOkCP]
        have hsz : sizeOf (Term.mk i (.const n (.def r) ty)) =
            1 + sizeOf i + (1 + sizeOf n + (1 + sizeOf r) + sizeOf ty) := by simp
        exact ⟨cdefE_of_wf hn.1.2, dOk_of_image hs N r (by omega) hn.1.1⟩
    | fvar _ _ => trivial
    | bvar _ _ => trivial
    | app f a ty =>
      simp only [Term.kind, TmNodeOk] at hn
      have hsz : sizeOf (Term.mk i (.app f a ty)) =
          1 + sizeOf i + (1 + sizeOf f + sizeOf a + sizeOf ty) := by simp
      exact ⟨dOk_of_image hs N f (by omega) hn.1, dOk_of_image hs N a (by omega) hn.2.1⟩
    | abs bty body ty =>
      simp only [Term.kind, TmNodeOk] at hn
      have hsz : sizeOf (Term.mk i (.abs bty body ty)) =
          1 + sizeOf i + (1 + sizeOf bty + sizeOf body + sizeOf ty) := by simp
      exact dOk_of_image hs N body (by omega) hn.2.1

/-!
## Good types
-/

mutual
/-- Every operator provenance in the type is smaller than `S`. -/
def TyPB (S : Nat) : HolType → Prop
  | .mk _ (.var _) => True
  | .mk _ (.op _ pr args) => sizeOf pr < S ∧ TyPBList S args

def TyPBList (S : Nat) : List HolType → Prop
  | [] => True
  | t :: ts => TyPB S t ∧ TyPBList S ts
end

mutual
theorem tyPB_of_size (S : Nat) : (t : HolType) → sizeOf t ≤ S → TyPB S t
  | .mk _ (.var _), _ => trivial
  | .mk i (.op n pr args), h => by
    have hsz : sizeOf (HolType.mk i (.op n pr args)) =
        1 + sizeOf i + (1 + sizeOf n + sizeOf pr + sizeOf args) := by simp
    exact ⟨by omega, tyPBList_of_size S args (by omega)⟩

theorem tyPBList_of_size (S : Nat) : (ts : List HolType) → sizeOf ts ≤ S → TyPBList S ts
  | [], _ => trivial
  | t :: ts, h => by
    have hsz : sizeOf (t :: ts) = 1 + sizeOf t + sizeOf ts := by simp
    exact ⟨tyPB_of_size S t (by omega), tyPBList_of_size S ts (by omega)⟩
end

/-- A type whose variables satisfy `X` and whose provenances are below `S`. -/
def TyGood (S : Nat) (X : String → Prop) (T : HolType) : Prop := tyVarsAll X T ∧ TyPB S T

theorem tyGood_arrow {S : Nat} (hS : 1 < S) {X : String → Prop} (i : Nat) (a b : HolType) :
    TyGood S X (arrowAt i a b) ↔ TyGood S X a ∧ TyGood S X b := by
  simp only [TyGood, arrowAt, tyVarsAll, tyVarsAllList, TyPB, TyPBList, and_true]
  have : sizeOf TyProv.undef = 1 := rfl
  constructor
  · intro h
    exact ⟨⟨h.1.1, h.2.2.1⟩, h.1.2, h.2.2.2⟩
  · intro h
    exact ⟨⟨h.1.1, h.2.1⟩, by omega, h.1.2, h.2.2⟩

mutual
theorem tyGood_all {S : Nat} {X : String → Prop} :
    (T : HolType) → TyGood S X T → TyAll (TyGood S X) T
  | .mk _ (.var _), h => by
    simp only [TyAll]
    exact h
  | .mk _ (.op _ _ args), h => by
    simp only [TyAll]
    exact ⟨h, tyGoodList_all (S := S) (X := X) args ⟨h.1, h.2.2⟩⟩

theorem tyGoodList_all {S : Nat} {X : String → Prop} :
    (ts : List HolType) → tyVarsAllList X ts ∧ TyPBList S ts → ∀ a, a ∈ ts → TyAll (TyGood S X) a
  | [], _, _, h => by cases h
  | t :: ts, h, a, ha => by
    cases ha with
    | head => exact tyGood_all t ⟨h.1.1, h.2.1⟩
    | tail _ ha => exact tyGoodList_all ts ⟨h.1.2, h.2.2⟩ a ha
end

theorem tyAll_mono {P Q : HolType → Prop} (h : ∀ U, P U → Q U) : (T : HolType) → TyAll P T → TyAll Q T
  | .mk _ (.var _), hT => by
    simp only [TyAll] at hT ⊢
    exact h _ hT
  | .mk _ (.op _ _ args), hT => by
    simp only [TyAll] at hT ⊢
    exact ⟨h _ hT.1, fun a ha => tyAll_mono h a (hT.2 a ha)⟩

mutual
theorem semTy_congrPB (V : VarInterp) (O O' : OpInterp) (S : Nat)
    (hO : ∀ n pr As, sizeOf pr < S → O n pr As = O' n pr As) :
    (t : HolType) → TyPB S t → semTy V O t = semTy V O' t
  | .mk _ (.var _), _ => rfl
  | .mk i (.op name prov args), h => by
    have hl : semTyList V O args = semTyList V O' args := semTyList_congrPB V O O' S hO args h.2
    have hp : sizeOf prov < S := h.1
    match prov, args, hl, hp with
    | .undef, [], _, hp =>
      simp only [semTy]
      rw [hO _ _ _ hp]
    | .undef, [a], hl, hp =>
      simp only [semTyList] at hl
      simp only [semTy]
      rw [hO _ _ _ hp, hl]
    | .undef, [a, b], hl, hp =>
      simp only [semTyList, List.cons.injEq] at hl
      simp only [semTy]
      rw [hO _ _ _ hp, hl.1, hl.2.1]
    | .undef, a :: b :: c :: rest, hl, hp =>
      simp only [semTyList, List.cons.injEq] at hl
      simp only [semTy]
      rw [hO _ _ _ hp, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]
    | .def q ws, args, hl, hp =>
      simp only [semTy]
      rw [hO _ _ _ hp, hl]

theorem semTyList_congrPB (V : VarInterp) (O O' : OpInterp) (S : Nat)
    (hO : ∀ n pr As, sizeOf pr < S → O n pr As = O' n pr As) :
    (ts : List HolType) → TyPBList S ts → semTyList V O ts = semTyList V O' ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [semTyList]
    rw [semTy_congrPB V O O' S hO t h.1, semTyList_congrPB V O O' S hO ts h.2]
end

/-- The oracle is `tdD` below `S`. -/
def AgreeBelow (B : DBase) (S : Nat) (o : Oracle) : Prop :=
  ∀ n pr As, sizeOf pr < S → o n pr As = tdD B n pr As

theorem agree_recO (B : DBase) (p : Term) (vs : List String) :
    AgreeBelow B (sizeOf (TyProv.def p vs)) (recO B p vs) := by
  intro n pr As h
  simp only [recO, dif_pos h]

theorem agree_tdD (B : DBase) (S : Nat) : AgreeBelow B S (tdD B) := fun _ _ _ _ => rfl

/-- At a good type, the instance's carrier at `V₁` is the type's carrier at
`V₂`, when each variable's carrier at `V₂` is its image's at `V₁`. -/
theorem carrier_coh (B : DBase) {S : Nat} {o₁ o₂ : Oracle} (h₁ : AgreeBelow B S o₁)
    (h₂ : AgreeBelow B S o₂) (V₁ V₂ : NeVar) (σ : String → HolType) {X : String → Prop}
    (hX : ∀ v, X v → semTy V₁.1 (opOf o₁) (σ v) = V₂.1 v) (T : HolType) (hT : TyGood S X T) :
    semTy V₁.1 (opOf o₁) (tySubst σ T) = semTy V₂.1 (opOf o₂) T := by
  rw [semTy_tySubst, semTy_congrV (varInst V₁.1 (opOf o₁) σ) V₂.1 _ T (tyVarsAll_mono hX T hT.1)]
  exact semTy_congrPB _ _ _ S (fun n pr As h => by simp only [opOf, h₁ n pr As h, h₂ n pr As h]) T hT.2

mutual
theorem tyGood_tySubst {S : Nat} {X : String → Prop} {τ : String → HolType} :
    (T : HolType) → TyPB S T → tyVarsAll (fun v => TyGood S X (τ v)) T → TyGood S X (tySubst τ T)
  | .mk _ (.var _), _, h => h
  | .mk _ (.op _ _ args), hp, hv => by
    have := tyGoodList_tySubst (S := S) (X := X) (τ := τ) args hp.2 hv
    exact ⟨this.1, hp.1, this.2⟩

theorem tyGoodList_tySubst {S : Nat} {X : String → Prop} {τ : String → HolType} :
    (ts : List HolType) → TyPBList S ts → tyVarsAllList (fun v => TyGood S X (τ v)) ts →
      tyVarsAllList X (tySubstList τ ts) ∧ TyPBList S (tySubstList τ ts)
  | [], _, _ => ⟨trivial, trivial⟩
  | t :: ts, hp, hv => by
    have h₁ := tyGood_tySubst (S := S) (X := X) (τ := τ) t hp.1 hv.1
    have h₂ := tyGoodList_tySubst (S := S) (X := X) (τ := τ) ts hp.2 hv.2
    exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩
end

mutual
theorem tyGood_vars_of_inst {S : Nat} {X : String → Prop} {τ : String → HolType} :
    (T : HolType) → TyGood S X (tySubst τ T) → tyVarsAll (fun v => TyGood S X (τ v)) T
  | .mk _ (.var _), h => h
  | .mk _ (.op _ _ args), h => tyGoodList_vars_of_inst (S := S) (X := X) (τ := τ) args h.1 h.2.2

theorem tyGoodList_vars_of_inst {S : Nat} {X : String → Prop} {τ : String → HolType} :
    (ts : List HolType) → tyVarsAllList X (tySubstList τ ts) → TyPBList S (tySubstList τ ts) →
      tyVarsAllList (fun v => TyGood S X (τ v)) ts
  | [], _, _ => trivial
  | t :: ts, hv, hp =>
    ⟨tyGood_vars_of_inst (S := S) (X := X) (τ := τ) t ⟨hv.1, hp.1⟩,
      tyGoodList_vars_of_inst (S := S) (X := X) (τ := τ) ts hv.2 hp.2⟩
end

theorem leafAll_tmTySubst (τ : String → HolType) {pc : OTName → CProv → HolType → Prop}
    {pf : OTName → HolType → Prop} {pt : HolType → Prop} :
    (t : Term) → leafAll pc pf pt t →
    leafAll (fun n p ty => ∃ U, ty = tySubst τ U ∧ pc n p U)
      (fun n ty => ∃ U, ty = tySubst τ U ∧ pf n U) (fun ty => ∃ U, ty = tySubst τ U ∧ pt U)
      (tmTySubst τ t)
  | .mk _ (.const _ _ U), h => ⟨U, rfl, h⟩
  | .mk _ (.fvar _ U), h => ⟨U, rfl, h⟩
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f a _), h => ⟨leafAll_tmTySubst τ f h.1, leafAll_tmTySubst τ a h.2⟩
  | .mk _ (.abs U body _), h => ⟨⟨U, rfl, h.1⟩, leafAll_tmTySubst τ body h.2⟩

/-- Every leaf and binder type, and every constant provenance, inside a term
of size at most `N` is smaller than `N`. -/
theorem leafAll_sizes : (t : Term) → (N : Nat) → sizeOf t ≤ N →
    leafAll (fun _ p ty => sizeOf ty < N ∧ sizeOf p < N) (fun _ ty => sizeOf ty < N)
      (fun ty => sizeOf ty < N) t
  | .mk i (.const n p ty), N, h => by
    simp only [Term.mk.sizeOf_spec, TKind.const.sizeOf_spec] at h
    exact ⟨by omega, by omega⟩
  | .mk i (.fvar n ty), N, h => by
    simp only [Term.mk.sizeOf_spec, TKind.fvar.sizeOf_spec] at h
    show sizeOf ty < N
    omega
  | .mk _ (.bvar _ _), _, _ => trivial
  | .mk i (.app f a ty), N, h => by
    simp only [Term.mk.sizeOf_spec, TKind.app.sizeOf_spec] at h
    exact ⟨leafAll_sizes f N (by omega), leafAll_sizes a N (by omega)⟩
  | .mk i (.abs bty body ty), N, h => by
    simp only [Term.mk.sizeOf_spec, TKind.abs.sizeOf_spec] at h
    exact ⟨by omega, leafAll_sizes body N (by omega)⟩

/-!
## The coherence theorem
-/

theorem tmTySubst_comp (σ τ : String → HolType) :
    (t : Term) → tmTySubst τ (tmTySubst σ t) = tmTySubst (tyComp σ τ) t
  | .mk _ (.const _ _ ty) => by simp only [tmTySubst, tySubst_comp]
  | .mk _ (.fvar _ ty) => by simp only [tmTySubst, tySubst_comp]
  | .mk _ (.bvar _ ty) => by simp only [tmTySubst, tySubst_comp]
  | .mk _ (.app f a ty) => by
    simp only [tmTySubst, tySubst_comp, tmTySubst_comp σ τ f, tmTySubst_comp σ τ a]
  | .mk _ (.abs bty body ty) => by
    simp only [tmTySubst, tySubst_comp, tmTySubst_comp σ τ body]

theorem dOk_leaves : (t : Term) → DOk t →
    leafAll (fun n p ty => InstE n p ty ∧ DOkCP p) (fun _ _ => True) (fun _ => True) t
  | .mk _ (.const _ _ _), h => h
  | .mk _ (.fvar _ _), _ => trivial
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f a _), h => ⟨dOk_leaves f h.1, dOk_leaves a h.2⟩
  | .mk _ (.abs _ b _), h => ⟨trivial, dOk_leaves b h⟩

theorem tyAll_self {P : HolType → Prop} : (T : HolType) → TyAll P T → P T
  | .mk _ (.var _), h => by simpa [TyAll] using h
  | .mk _ (.op _ _ _), h => by
    simp only [TyAll] at h
    exact h.1

/-- What a constant must be for coherence. -/
def CGood (S N : Nat) (X : String → Prop) (n : OTName) (p : CProv) (ty : HolType) : Prop :=
  TyGood S X ty ∧ InstE n p ty ∧
    match p with
    | .def r => sizeOf r < N ∧ sizeOf r < S ∧ CdefE r ∧ DOk r
    | .abs _ tp => sizeOf tp < S
    | .rep _ tp => sizeOf tp < S
    | .undef => True

/-- Every leaf of the term is good, and its constant definitions are below
`N`. -/
def TGood (S N : Nat) (X : String → Prop) (t : Term) : Prop :=
  leafAll (CGood S N X) (fun _ ty => TyGood S X ty) (TyGood S X) t

/-- A good definition's instance by a good substitution is good. -/
theorem tgood_inst {S : Nat} {X : String → Prop} {τ : String → HolType} {r : Term}
    (hT : TyGood S X (tySubst τ r.typeOf)) (hrS : sizeOf r < S)
    (hcov : ∀ P : String → Prop, tyVarsAll P r.typeOf → TyIn P r) (hdok : DOk r) :
    TGood S (sizeOf r) X (tmTySubst τ r) := by
  have hin := hcov _ (tyGood_vars_of_inst (S := S) (X := X) (τ := τ) r.typeOf hT)
  have hall := leafAll_and r (leafAll_and r hin (leafAll_sizes r (sizeOf r) (Nat.le_refl _)))
    (dOk_leaves r hdok)
  have hinst := leafAll_tmTySubst τ r hall
  have good : ∀ U, tyVarsAll (fun v => TyGood S X (τ v)) U → sizeOf U < sizeOf r →
      TyGood S X (tySubst τ U) := fun U hv hs =>
    tyGood_tySubst U (tyPB_of_size S U (by omega)) hv
  refine leafAll_mono ?_ ?_ ?_ _ hinst
  · intro n p ty ⟨U, hU, ⟨hv, hs, _⟩, hinstE, hcp⟩
    subst hU
    refine ⟨good U hv hs, hinstE.inst τ, ?_⟩
    cases p with
    | undef => trivial
    | abs nm tp =>
      show sizeOf tp < S
      have : sizeOf (CProv.abs nm tp) = 1 + sizeOf nm + sizeOf tp := by simp
      omega
    | rep nm tp =>
      show sizeOf tp < S
      have : sizeOf (CProv.rep nm tp) = 1 + sizeOf nm + sizeOf tp := by simp
      omega
    | «def» r' =>
      have : sizeOf (CProv.def r') = 1 + sizeOf r' := by simp
      exact ⟨by omega, by omega, hcp.1, hcp.2⟩
  · intro n ty ⟨U, hU, ⟨hv, hs⟩, _⟩
    subst hU
    exact good U hv hs
  · intro ty ⟨U, hU, ⟨hv, hs⟩, _⟩
    subst hU
    exact good U hv hs

theorem wt_tyGood {S : Nat} (hS : 1 < S) {N : Nat} {X : String → Prop} :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty → TGood S N X t →
    (∀ x, x ∈ Γ → TyGood S X x) → TyGood S X ty
  | _, _, _, .bvar _ _ ty _ h, _, hΓ => hΓ ty (List.mem_of_getElem? h)
  | _, _, _, .fvar _ _ _ _, hl, _ => hl
  | _, _, _, .const _ _ _ _ _, hl, _ => hl.1
  | _, _, _, .app _ _ _ _ _ _ _ wf _, hl, hΓ =>
    ((tyGood_arrow hS _ _ _).mp (wt_tyGood hS wf hl.1 hΓ)).2
  | _, _, _, .abs _ _ _ _ _ _ wb, hl, hΓ =>
    (tyGood_arrow hS _ _ _).mpr ⟨hl.1, wt_tyGood hS wb hl.2 (fun x hx => by
      cases hx with
      | head => exact hl.1
      | tail _ hx => exact hΓ x hx)⟩

section Coh

variable (B : DBase) {S : Nat} (hS : 1 < S) {o₁ o₂ : Oracle} (h₁ : AgreeBelow B S o₁)
  (h₂ : AgreeBelow B S o₂) (V₁ V₂ : NeVar) (σ : String → HolType) {X : String → Prop}
  (hX : ∀ v, X v → semTy V₁.1 (opOf o₁) (σ v) = V₂.1 v)

/-- Environments that agree, the first at the instantiated context. -/
def EnvR : (Γ : List HolType) → Env V₁.1 (opOf o₁) (Γ.map (tySubst σ)) →
    Env V₂.1 (opOf o₂) Γ → Prop
  | [], _, _ => True
  | _ :: Γ, ρ₁, ρ₂ => HEq ρ₁.1 ρ₂.1 ∧ EnvR Γ ρ₁.2 ρ₂.2

theorem envGet_rel : (Γ : List HolType) → (ρ₁ : Env V₁.1 (opOf o₁) (Γ.map (tySubst σ))) →
    (ρ₂ : Env V₂.1 (opOf o₂) Γ) → EnvR V₁ V₂ σ Γ ρ₁ ρ₂ →
    (i : Nat) → (ty : HolType) → (h : Γ[i]? = some ty) →
    (h' : (Γ.map (tySubst σ))[i]? = some (tySubst σ ty)) →
    HEq (envGet (Γ.map (tySubst σ)) ρ₁ i (tySubst σ ty) h') (envGet Γ ρ₂ i ty h)
  | [], _, _, _, _, _, h, _ => by simp at h
  | a :: Γ, ρ₁, ρ₂, hρ, 0, ty, h, h' => by
    have hty : a = ty := by simpa using h
    subst hty
    exact hρ.1
  | _ :: Γ, ρ₁, ρ₂, hρ, i + 1, ty, h, h' =>
    envGet_rel Γ ρ₁.2 ρ₂.2 hρ.2 i ty (List.getElem?_cons_succ ▸ h)
      (List.getElem?_cons_succ ▸ h')

theorem dfltVal_heq {T₁ T₂ : HolType}
    (hcar : semTy V₁.1 (opOf o₁) T₁ = semTy V₂.1 (opOf o₂) T₂) :
    HEq (dfltVal o₁ V₁ T₁) (dfltVal o₂ V₂ T₂) :=
  heq_choice hcar _ _

theorem dite_map_heq {X₁ X₂ : Type} {d₁ d₂ : TDData} (hd : d₁ = d₂) (hcar : X₁ = X₂)
    (F : (d : TDData) → Type) (f : (d : TDData) → F d) (dflt₁ : X₁) (dflt₂ : X₂)
    (hdf : HEq dflt₁ dflt₂) :
    HEq (if hc : X₁ = F d₁ then cast hc.symm (f d₁) else dflt₁)
      (if hc : X₂ = F d₂ then cast hc.symm (f d₂) else dflt₂) := by
  subst hd hcar
  have := eq_of_heq hdf
  subst this
  rfl

theorem absVal_coh {tname : OTName} {tprov : TyProv} {T₁ T₂ : HolType}
    (hcar : semTy V₁.1 (opOf o₁) T₁ = semTy V₂.1 (opOf o₂) T₂)
    (hargs : (absArgs T₁).map (semTyList V₁.1 (opOf o₁)) =
      (absArgs T₂).map (semTyList V₂.1 (opOf o₂)))
    (hd : ∀ As, o₁ tname tprov As = o₂ tname tprov As) :
    HEq (absVal o₁ V₁ tname tprov T₁) (absVal o₂ V₂ tname tprov T₂) := by
  unfold absVal
  cases tprov with
  | undef => exact dfltVal_heq V₁ V₂ hcar
  | «def» q ws =>
    cases ha₁ : absArgs T₁ <;> cases ha₂ : absArgs T₂ <;> rw [ha₁, ha₂] at hargs <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hargs
    · exact dfltVal_heq V₁ V₂ hcar
    · rename_i a₁ a₂
      exact dite_map_heq (by rw [hargs]; exact hd _) hcar (fun d => d.R → carOf d) absMap _ _
        (dfltVal_heq V₁ V₂ hcar)

theorem repVal_coh {tname : OTName} {tprov : TyProv} {T₁ T₂ : HolType}
    (hcar : semTy V₁.1 (opOf o₁) T₁ = semTy V₂.1 (opOf o₂) T₂)
    (hargs : (repArgs T₁).map (semTyList V₁.1 (opOf o₁)) =
      (repArgs T₂).map (semTyList V₂.1 (opOf o₂)))
    (hd : ∀ As, o₁ tname tprov As = o₂ tname tprov As) :
    HEq (repVal o₁ V₁ tname tprov T₁) (repVal o₂ V₂ tname tprov T₂) := by
  unfold repVal
  cases tprov with
  | undef => exact dfltVal_heq V₁ V₂ hcar
  | «def» q ws =>
    cases ha₁ : repArgs T₁ <;> cases ha₂ : repArgs T₂ <;> rw [ha₁, ha₂] at hargs <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hargs
    · exact dfltVal_heq V₁ V₂ hcar
    · rename_i a₁ a₂
      exact dite_map_heq (by rw [hargs]; exact hd _) hcar (fun d => carOf d → d.R) repMap _ _
        (dfltVal_heq V₁ V₂ hcar)

end Coh

section CohMain

variable (B : DBase) {S : Nat} (hS : 1 < S) {o₁ o₂ : Oracle} (h₁ : AgreeBelow B S o₁)
  (h₂ : AgreeBelow B S o₂) (V₁ V₂ : NeVar) (σ : String → HolType) {X : String → Prop}
  (hX : ∀ v, X v → semTy V₁.1 (opOf o₁) (σ v) = V₂.1 v)

/-- Coherence for every constant definition below `N`. -/
def HDefs (N : Nat) : Prop :=
  ∀ (r : Term) (n : OTName) (τ : String → HolType), sizeOf r < N → sizeOf r < S → CdefE r →
    DOk r → TyGood S X (tySubst τ r.typeOf) →
    HEq ((defModel (arModel B o₁ V₁)).const n (.def r) (tySubst σ (tySubst τ r.typeOf)))
      ((defModel (arModel B o₂ V₂)).const n (.def r) (tySubst τ r.typeOf))

theorem genArgs_good {τ : String → HolType} {G : HolType} {ws : List String}
    (hG : tyVarsAll (fun v => TyGood S X (τ v)) G →
      tyVarsAllList (fun v => TyGood S X (τ v)) (tvars ws))
    (hT : TyGood S X (tySubst τ G)) : ∀ v, v ∈ ws → TyGood S X (τ v) :=
  tyVarsAllList_tvars _ ws (hG (tyGood_vars_of_inst G hT))

include h₁ h₂ hX in
theorem tvars_carrier {τ : String → HolType} {ws : List String}
    (hgood : ∀ v, v ∈ ws → TyGood S X (τ v)) :
    semTyList V₁.1 (opOf o₁) (tySubstList (tyComp τ σ) (tvars ws)) =
      semTyList V₂.1 (opOf o₂) (tySubstList τ (tvars ws)) := by
  rw [semTyList_inst_tvars, semTyList_inst_tvars]
  refine List.map_congr_left fun v hv => ?_
  show semTy V₁.1 (opOf o₁) (tySubst σ (τ v)) = _
  exact carrier_coh B h₁ h₂ V₁ V₂ σ hX _ (hgood v hv)

include hS h₁ h₂ hX in
/-- The coherence theorem, given coherence of the definitions below `N`. -/
theorem coh_terms (N : Nat) (hdefs : HDefs B (S := S) (o₁ := o₁) (o₂ := o₂) V₁ V₂ σ (X := X) N) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) → TGood S N X t →
    (∀ x, x ∈ Γ → TyGood S X x) →
    (ρ₁ : Env V₁.1 (opOf o₁) (Γ.map (tySubst σ))) → (ρ₂ : Env V₂.1 (opOf o₂) Γ) →
    EnvR V₁ V₂ σ Γ ρ₁ ρ₂ →
    HEq (denote (defModel (arModel B o₁ V₁)) ρ₁ (instWtR σ w))
      (denote (defModel (arModel B o₂ V₂)) ρ₂ w)
  | Γ, _, _, .bvar _ i ty _ h, _, _, ρ₁, ρ₂, hρ => by
    simp only [instWtR, denote]
    exact envGet_rel V₁ V₂ σ Γ ρ₁ ρ₂ hρ i ty h _
  | _, _, _, .fvar _ n ty _, hl, _, _, _, _ =>
    dfltVal_heq V₁ V₂ (carrier_coh B h₁ h₂ V₁ V₂ σ hX ty hl)
  | _, _, _, .const _ n p ty _, hl, _, _, _, _ => by
    have hcar := carrier_coh B h₁ h₂ V₁ V₂ σ hX ty hl.1
    simp only [instWtR, denote]
    cases p with
    | undef =>
      exact B.coh V₁ V₂ _ _ _ _ σ n ty hl.2.1
        (tyAll_mono (fun U hU => carrier_coh B h₁ h₂ V₁ V₂ σ hX U hU) ty (tyGood_all ty hl.1))
    | «def» r =>
      obtain ⟨τ, hτ⟩ := hl.2.1
      subst hτ
      obtain ⟨hrN, hrS, hcd, hdok⟩ := hl.2.2
      exact hdefs r n τ hrN hrS hcd hdok hl.1
    | abs tname tprov =>
      show HEq (absVal o₁ V₁ tname tprov (tySubst σ ty)) (absVal o₂ V₂ tname tprov ty)
      have hd : ∀ As, o₁ tname tprov As = o₂ tname tprov As := fun As => by
        have hs : sizeOf tprov < S := hl.2.2
        rw [h₁ _ _ _ hs, h₂ _ _ _ hs]
      cases tprov with
      | undef => exact dfltVal_heq V₁ V₂ hcar
      | «def» q ws =>
        obtain ⟨τ, hτ⟩ := hl.2.1
        subst hτ
        refine absVal_coh V₁ V₂ hcar ?_ hd
        rw [tySubst_comp]
        have hgood := genArgs_good (S := S) (X := X) (G := arrowAt 0 (firstArg q.typeOf)
          (.mk 0 (.op tname (.def q ws) (tvars ws)))) (ws := ws) (fun h => h.2.1) hl.1
        simp only [absArgs, tySubst, tySubstList, arrowAt, HolType.kind, Option.map_some]
        exact congrArg some (tvars_carrier B h₁ h₂ V₁ V₂ σ hX hgood)
    | rep tname tprov =>
      show HEq (repVal o₁ V₁ tname tprov (tySubst σ ty)) (repVal o₂ V₂ tname tprov ty)
      have hd : ∀ As, o₁ tname tprov As = o₂ tname tprov As := fun As => by
        have hs : sizeOf tprov < S := hl.2.2
        rw [h₁ _ _ _ hs, h₂ _ _ _ hs]
      cases tprov with
      | undef => exact dfltVal_heq V₁ V₂ hcar
      | «def» q ws =>
        obtain ⟨τ, hτ⟩ := hl.2.1
        subst hτ
        refine repVal_coh V₁ V₂ hcar ?_ hd
        rw [tySubst_comp]
        have hgood := genArgs_good (S := S) (X := X) (G := arrowAt 0
          (.mk 0 (.op tname (.def q ws) (tvars ws))) (firstArg q.typeOf)) (ws := ws)
          (fun h => h.1) hl.1
        simp only [repArgs, tySubst, tySubstList, arrowAt, HolType.kind, Option.map_some]
        exact congrArg some (tvars_carrier B h₁ h₂ V₁ V₂ σ hX hgood)
  | Γ, _, _, .app _ _ _ dom cod iArr _ wf wa, hl, hΓ, ρ₁, ρ₂, hρ => by
    have hfg := (tyGood_arrow hS _ _ _).mp (wt_tyGood hS wf hl.1 hΓ)
    simp only [instWtR, denote]
    exact heq_app (carrier_coh B h₁ h₂ V₁ V₂ σ hX dom hfg.1)
      (carrier_coh B h₁ h₂ V₁ V₂ σ hX cod hfg.2)
      (coh_terms N hdefs wf hl.1 hΓ ρ₁ ρ₂ hρ) (coh_terms N hdefs wa hl.2 hΓ ρ₁ ρ₂ hρ)
  | Γ, _, _, .abs _ _ bty cod iArr _ wb, hl, hΓ, ρ₁, ρ₂, hρ => by
    have hΓ' : ∀ x, x ∈ bty :: Γ → TyGood S X x := fun x hx => by
      cases hx with
      | head => exact hl.1
      | tail _ hx => exact hΓ x hx
    have hcod := wt_tyGood hS wb hl.2 hΓ'
    simp only [instWtR, denote]
    exact heq_fun (carrier_coh B h₁ h₂ V₁ V₂ σ hX bty hl.1)
      (carrier_coh B h₁ h₂ V₁ V₂ σ hX cod hcod) fun v v' hv =>
        coh_terms N hdefs wb hl.2 hΓ' (envWith _ v ρ₁) (envWith _ v' ρ₂) ⟨hv, hρ⟩

include hS h₁ h₂ hX in
/-- Coherence of every constant definition, by induction on its size. -/
theorem coh_defs : ∀ N, HDefs B (S := S) (o₁ := o₁) (o₂ := o₂) V₁ V₂ σ (X := X) N := by
  intro N
  induction N with
  | zero => intro r _ _ h; omega
  | succ N ih =>
    intro r n τ hN hrS hcd hdok hT
    obtain ⟨_, ⟨wr⟩, hcov⟩ := hcd
    have ds₁ := dval_spec (arModel B o₁ V₁) wr hcov (tyComp τ σ)
    have hT₁ : HEq (dval (arModel B o₁ V₁) r (tySubst σ (tySubst τ r.typeOf)))
        (dval (arModel B o₁ V₁) r (tySubst (tyComp τ σ) r.typeOf)) := by
      rw [tySubst_comp]
    have ds₂ := dval_spec (arModel B o₂ V₂) wr hcov τ
    have hmono : HDefs B (S := S) (o₁ := o₁) (o₂ := o₂) V₁ V₂ σ (X := X) (sizeOf r) :=
      fun r' n' τ' h' => ih r' n' τ' (by omega)
    have hterm := coh_terms B hS h₁ h₂ V₁ V₂ σ hX (sizeOf r) hmono (instWtR τ wr)
      (tgood_inst hT hrS hcov hdok) (fun _ h => by cases h) () () trivial
    have mid := denote_heq_of_eq (defModel (arModel B o₁ V₁)) (tmTySubst_comp τ σ r)
      (tySubst_comp τ σ _) (instWtR σ (instWtR τ wr)) (instWtR (tyComp τ σ) wr) ()
    exact hT₁.trans (ds₁.trans (mid.symm.trans (hterm.trans ds₂.symm)))

include hS h₁ h₂ hX in
/-- A good term's instance by `σ`, at `V₁`, has the value the term has at
`V₂`, when each variable's carrier at `V₂` is its image's at `V₁`. -/
theorem coherence {N : Nat} {t : Term} {ty : HolType} (w : Wt [] t ty) (ht : TGood S N X t) :
    HEq (denote (defModel (arModel B o₁ V₁)) (Γ := []) () (instWtR σ w))
      (denote (defModel (arModel B o₂ V₂)) (Γ := []) () w) :=
  coh_terms B hS h₁ h₂ V₁ V₂ σ hX N (coh_defs B hS h₁ h₂ V₁ V₂ σ hX N) w ht
    (fun _ h => by cases h) () () trivial

end CohMain

/-!
## The second theorem of a type definition
-/

/-- A type definition's predicate is good for coherence at its own size. -/
theorem tgood_pred {p : Term} {vs : List String} (hv : TyIn (fun v => v ∈ vs) p) (hdok : DOk p) :
    TGood (sizeOf (TyProv.def p vs)) (sizeOf p) (fun v => v ∈ vs) p := by
  have hS : sizeOf (TyProv.def p vs) = 1 + sizeOf p + sizeOf vs := by simp
  have hall := leafAll_and p (leafAll_and p hv (leafAll_sizes p (sizeOf p) (Nat.le_refl _)))
    (dOk_leaves p hdok)
  refine leafAll_mono ?_ ?_ ?_ _ hall
  · intro n q ty ⟨⟨hvt, hs, hq⟩, hinst, hcp⟩
    refine ⟨⟨hvt, tyPB_of_size _ ty (by omega)⟩, hinst, ?_⟩
    cases q with
    | undef => trivial
    | abs nm tp =>
      show sizeOf tp < _
      have : sizeOf (CProv.abs nm tp) = 1 + sizeOf nm + sizeOf tp := by simp
      omega
    | rep nm tp =>
      show sizeOf tp < _
      have : sizeOf (CProv.rep nm tp) = 1 + sizeOf nm + sizeOf tp := by simp
      omega
    | «def» r =>
      have : sizeOf (CProv.def r) = 1 + sizeOf r := by simp
      exact ⟨by omega, by omega, hcp.1, hcp.2⟩
  · intro n ty ⟨⟨hvt, hs⟩, _⟩
    exact ⟨hvt, tyPB_of_size _ ty (by omega)⟩
  · intro ty ⟨⟨hvt, hs⟩, _⟩
    exact ⟨hvt, tyPB_of_size _ ty (by omega)⟩

theorem exists_of_heq_pred {R R' : Type} (hR : R = R') {P : R → Prop} {P' : R' → Prop}
    (hP : HEq P' P) (h : ∃ y, P' y) : ∃ y, P y := by
  subst hR
  cases hP
  exact h

section RepAbs

variable (B : DBase) (V : NeVar) (name absN repN : OTName) (p : Term) (vs : List String)
  (σ : String → HolType) (wp : Wt [] p (arrowAt 0 (firstArg p.typeOf) (boolAt 0)))
  (hv : TyIn (fun v => v ∈ vs) p) (hdok : DOk p)

/-- The assignment of the definition's variables to the instance carriers. -/
noncomputable def instV : NeVar :=
  ⟨bindV vs (semTyList V.1 (opOf (tdD B)) (tySubstList σ (tvars vs))),
    bindV_ne vs _ (semTyList_nonempty _ _ V.2 (opOf_ne _) _)⟩

include hv hdok in
/-- The predicate's instance, in the model, is the predicate at the instance
carriers. -/
theorem pred_coh :
    HEq (denote (tdModel B V) (Γ := []) () (instWtR σ wp))
      (denote (defModel (arModel B (recO B p vs) (instV B V vs σ))) (Γ := []) () wp) := by
  have hS : 1 < sizeOf (TyProv.def p vs) := by
    have : sizeOf (TyProv.def p vs) = 1 + sizeOf p + sizeOf vs := by simp
    have : 0 < sizeOf p := by cases p; simp; omega
    omega
  refine coherence B hS (agree_tdD B _) (agree_recO B p vs) V (instV B V vs σ) σ ?_ wp
    (tgood_pred hv hdok)
  intro v hvs
  show semTy V.1 (opOf (tdD B)) (σ v) =
    bindV vs (semTyList V.1 (opOf (tdD B)) (tySubstList σ (tvars vs))) v
  rw [semTyList_inst_tvars]
  exact (bindV_map (fun v => semTy V.1 (opOf (tdD B)) (σ v)) vs v hvs).symm

theorem instD_pred (hA : ∀ A, A ∈ semTyList V.1 (opOf (tdD B)) (tySubstList σ (tvars vs)) →
      Nonempty A) :
    HEq (instD B V name p vs σ).pred
      (denote (defModel (arModel B (recO B p vs) (instV B V vs σ))) (Γ := []) () wp) := by
  unfold instD
  rw [tdD, dif_pos hA]
  apply heq_of_eq
  funext y
  simp only [dif_pos (⟨wp⟩ : Nonempty _)]
  show appPred _ y = _
  unfold appPred
  rw [denote_unique _ (Classical.choice ⟨wp⟩) wp ()]
  rfl

end RepAbs

section RepAbs2

variable (B : DBase) (V : NeVar) (name absN repN : OTName) (p : Term) (vs : List String)
  (σ : String → HolType) (wp : Wt [] p (arrowAt 0 (firstArg p.typeOf) (boolAt 0)))
  (hv : TyIn (fun v => v ∈ vs) p) (hdok : DOk p)
  (hvars : tyVarsAll (fun v => v ∈ vs) (firstArg p.typeOf))

include hv hdok hvars in
/-- The second theorem of a type definition,
`(λr. rep (abs r) = r) = (λr. p r)`, is true at every type instance at which
the predicate's instance is inhabited. -/
theorem tdModel_repAbs
    (hinh : ∃ y, appPred (denote (tdModel B V) (Γ := []) () (instWtR σ wp)) y) :
    Holds (tdModel B V) (tmTySubst σ (semEqTerm (tdRepAbsL name absN repN p vs (firstArg p.typeOf))
      (tdRepAbsR p (firstArg p.typeOf)) (arrowAt 0 (firstArg p.typeOf) (boolAt 0)))) := by
  rw [tmTySubst_semEq]
  refine (holds_semEq _).mpr ⟨instWtR σ (wtRepAbsL name absN repN p vs _),
    instWtR σ (wtRepAbsR p _ wp), ?_⟩
  have hA : ∀ A, A ∈ semTyList V.1 (opOf (tdD B)) (tySubstList σ (tvars vs)) → Nonempty A :=
    semTyList_nonempty _ _ V.2 (opOf_ne _) _
  have hP : HEq (denote (tdModel B V) (Γ := []) () (instWtR σ wp)) (instD B V name p vs σ).pred :=
    (pred_coh B V p vs σ wp hv hdok).trans (instD_pred B V name p vs σ wp hA).symm
  have hR := rTy_carrier B V name p vs σ hvars
  have hinh' : ∃ y, (instD B V name p vs σ).pred y := exists_of_heq_pred hR.symm hP hinh
  funext r
  have ha : ∀ (h : ([tySubst σ (firstArg p.typeOf)] : List HolType)[0]? =
      some (tySubst σ (firstArg p.typeOf))),
      envGet [tySubst σ (firstArg p.typeOf)]
        (envWith (tySubst σ (firstArg p.typeOf)) (Γ := []) r ()) 0
        (tySubst σ (firstArg p.typeOf)) h = r :=
    fun h => (envGet_proof_irrel _ h rfl).trans (envGet_zero (Γ := []) r ())
  simp only [instWtR, wtRepAbsL, wtRepAbsR, wtSemEq, wtEqConst, denote, ha]
  have hlc : lcAt ([] : List HolType).length (tmTySubst σ p) = true := wt_lc (instWtR σ wp)
  have hrhs : denote (tdModel B V) (Γ := [tySubst σ (firstArg p.typeOf)])
      (envWith (tySubst σ (firstArg p.typeOf)) (Γ := []) r ())
      (instWtR σ (weakenUnder [] [firstArg p.typeOf] (Γ := []) wp (wt_lc wp))) =
      denote (tdModel B V) (Γ := []) () (instWtR σ wp) :=
    (denote_unique (tdModel B V) (Γ := [tySubst σ (firstArg p.typeOf)]) _
      (weakenUnder [] [tySubst σ (firstArg p.typeOf)] (Γ := []) (instWtR σ wp) hlc) _).trans
      (denote_weakenUnder (tdModel B V) [] [tySubst σ (firstArg p.typeOf)] [] (instWtR σ wp) hlc
        () (envWith _ (Γ := []) r ()) ())
  refine Eq.trans ?_ (congrFun hrhs r).symm
  have heqc : (tdModel B V).const eqName .undef (arrowAt 0 (tySubst σ (firstArg p.typeOf))
      (arrowAt 0 (tySubst σ (firstArg p.typeOf)) (tySubst σ (boolAt 0)))) = fun x y => x = y :=
    (tdModel B V).eqStd _ 0 0 0
  rw [heqc]
  show ((repVal (tdD B) V name (.def p vs)
      (tySubst σ (arrowAt 0 (tdTy name p vs) (firstArg p.typeOf))) :
        semTy V.1 (opOf (tdD B)) (tySubst σ (tdTy name p vs)) →
          semTy V.1 (opOf (tdD B)) (tySubst σ (firstArg p.typeOf)))
      ((absVal (tdD B) V name (.def p vs)
        (tySubst σ (arrowAt 0 (firstArg p.typeOf) (tdTy name p vs))) :
          semTy V.1 (opOf (tdD B)) (tySubst σ (firstArg p.typeOf)) →
            semTy V.1 (opOf (tdD B)) (tySubst σ (tdTy name p vs))) r) = r) =
    appPred (denote (tdModel B V) (Γ := []) () (instWtR σ wp)) r
  rw [absVal_inst B V name p vs σ hvars, repVal_inst B V name p vs σ hvars]
  exact cast_rep_abs hR.symm rfl (absMap (instD B V name p vs σ)) (repMap (instD B V name p vs σ))
    _ _ hP (repMap_absMap _ hinh') _ _ r

end RepAbs2

end PanZk.HolMeta

namespace PanZk.HolMeta

open PanZk.OpenTheory

mutual
theorem eraseTy_idem : (t : HolType) → eraseTy (eraseTy t) = eraseTy t
  | .mk _ k => by simp only [eraseTy, eraseTyKind_idem k]

theorem eraseTyKind_idem : (k : TyKind) → eraseTyKind (eraseTyKind k) = eraseTyKind k
  | .var _ => rfl
  | .op n p args => by simp only [eraseTyKind, eraseTyProv_idem p, eraseTyList_idem args]

theorem eraseTyProv_idem : (p : TyProv) → eraseTyProv (eraseTyProv p) = eraseTyProv p
  | .undef => rfl
  | .def pred vars => by simp only [eraseTyProv, eraseTm_idem pred]

theorem eraseTyList_idem : (ts : List HolType) → eraseTyList (eraseTyList ts) = eraseTyList ts
  | [] => rfl
  | t :: ts => by simp only [eraseTyList, eraseTy_idem t, eraseTyList_idem ts]

theorem eraseCProv_idem : (p : CProv) → eraseCProv (eraseCProv p) = eraseCProv p
  | .undef => rfl
  | .def r => by simp only [eraseCProv, eraseTm_idem r]
  | .abs n p => by simp only [eraseCProv, eraseTyProv_idem p]
  | .rep n p => by simp only [eraseCProv, eraseTyProv_idem p]

theorem eraseTm_idem : (t : Term) → eraseTm (eraseTm t) = eraseTm t
  | .mk _ k => by simp only [eraseTm, eraseTKind_idem k]

theorem eraseTKind_idem : (k : TKind) → eraseTKind (eraseTKind k) = eraseTKind k
  | .const n p ty => by simp only [eraseTKind, eraseCProv_idem p, eraseTy_idem ty]
  | .fvar n ty => by simp only [eraseTKind, eraseTy_idem ty]
  | .bvar i ty => by simp only [eraseTKind, eraseTy_idem ty]
  | .app f a ty => by simp only [eraseTKind, eraseTm_idem f, eraseTm_idem a, eraseTy_idem ty]
  | .abs bty b ty => by simp only [eraseTKind, eraseTy_idem bty, eraseTm_idem b, eraseTy_idem ty]
end

/-- An erased term is fixed by the substitution that keeps every variable. -/
theorem tmTySubst_σ0_of_erased {t : Term} (h : eraseTm t = t) : tmTySubst σ0 t = t := by
  rw [← h, tmTySubst_σ0]

end PanZk.HolMeta
