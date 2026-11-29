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

end PanZk.HolMeta
