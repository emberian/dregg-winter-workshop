import PanZk.HolMeta.FrameSound
import PanZk.HolMeta.Ser
import PanZk.HolMeta.Clean

/-!
The general models of a theory form a class.

`derivClass axs` is the frames that, under every valuation of the free
variables, are closed under comprehension and satisfy every clean sequent
derivable from `axs`. It is closed under reindexing. Reindexing by `σ`
merges variables whose types `σ` identifies, and a valuation of the
reindexed frame can still tell them apart, so the variables are first
renamed apart: a variable is renamed by the serialization of its name and
type, which is injective. After that the reindexed frame under any valuation
is the original frame under a valuation, on the renamed and instantiated
term.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-- A name for the variable `n : ty` that determines both. -/
def renameVar (n : OTName) (ty : HolType) : OTName := ⟨serStrs n.comps ++ serTy ty⟩

theorem renameVar_inj {n n' : OTName} {ty ty' : HolType}
    (h : renameVar n ty = renameVar n' ty') : n = n' ∧ ty = ty' := by
  simp only [renameVar, OTName.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := serStrs_pre _ _ _ _ h
  have h₃ := ((ser_pre (sizeOf ty)).2.1 ty ty' (Nat.le_refl _) [] [] (by simpa using h₂)).1
  obtain ⟨c⟩ := n
  obtain ⟨c'⟩ := n'
  simp only at h₁
  subst h₁
  exact ⟨rfl, h₃⟩

/-- Rename every variable apart. -/
def renameMap : FvMap := fun n ty =>
  some ⟨.mk 0 (.fvar (renameVar n ty) ty), Wt.fvar [] _ _ 0⟩

/-- A valuation of `F` that gives the renamed variable of `n : ty`, at the
instantiated type, the value `φ` gives `n : ty`. -/
noncomputable def pullVal (F : Frame) (σ : String → HolType)
    (φ : (n : OTName) → (ty : HolType) → F.D (tySubst σ ty)) :
    (m : OTName) → (ty' : HolType) → F.D ty' :=
  fun m ty' =>
    if h : ∃ n ty, m = renameVar n ty ∧ ty' = tySubst σ ty then
      cast (congrArg F.D (Classical.choose_spec (Classical.choose_spec h)).2.symm)
        (φ (Classical.choose h) (Classical.choose (Classical.choose_spec h)))
    else F.fvar m ty'

theorem pullVal_spec (F : Frame) (σ : String → HolType)
    (φ : (n : OTName) → (ty : HolType) → F.D (tySubst σ ty)) (n : OTName) (ty : HolType) :
    pullVal F σ φ (renameVar n ty) (tySubst σ ty) = φ n ty := by
  have h : ∃ n' ty', renameVar n ty = renameVar n' ty' ∧ tySubst σ ty = tySubst σ ty' :=
    ⟨n, ty, rfl, rfl⟩
  have key : ∀ (n' : OTName) (ty' : HolType)
      (hs : renameVar n ty = renameVar n' ty' ∧ tySubst σ ty = tySubst σ ty'),
      cast (congrArg F.D hs.2.symm) (φ n' ty') = φ n ty := by
    intro n' ty' hs
    obtain ⟨hn, hty⟩ := renameVar_inj hs.1
    subst hn hty
    rfl
  unfold pullVal
  rw [dif_pos h]
  exact key _ _ (Classical.choose_spec (Classical.choose_spec h))

/-- A reindexed frame under any valuation is the frame under the pulled
valuation, on the renamed and instantiated term. -/
theorem den_reindex_setFvar (F : Frame) (σ : String → HolType)
    (φ : (n : OTName) → (ty : HolType) → F.D (tySubst σ ty))
    {Γ : List HolType} {t : Term} {ty : HolType} (w : Wt Γ t ty)
    (ρ : EnvD (F.reindex σ).D Γ) :
    den ((F.reindex σ).setFvar φ) ρ w =
      den (F.setFvar (pullVal F σ φ)) (gEnvInst σ Γ ρ) (instWtR σ (fvSubstWt renameMap w)) := by
  have hval : gFvVal ((F.setFvar (pullVal F σ φ)).reindex σ) renameMap = φ := by
    funext n ty
    exact pullVal_spec F σ φ n ty
  have h₁ := den_fvSubst ((F.setFvar (pullVal F σ φ)).reindex σ) renameMap w ρ
  have h₂ := den_inst (F.setFvar (pullVal F σ φ)) σ (fvSubstWt renameMap w) ρ
  have h₁' : den ((F.setFvar (pullVal F σ φ)).reindex σ) ρ (fvSubstWt renameMap w) =
      den ((F.reindex σ).setFvar φ) ρ w := by
    rw [h₁]
    show den ((F.reindex σ).setFvar
      (gFvVal ((F.setFvar (pullVal F σ φ)).reindex σ) renameMap)) ρ w = _
    rw [hval]
  exact h₁'.symm.trans h₂.symm

theorem renameMap_clean : ∀ n ty p, renameMap n ty = some p → CleanTm p.1 := by
  intro n ty p h
  simp only [renameMap, Option.some.injEq] at h
  subst h
  rfl

/-- The frames that, under every valuation, are closed under comprehension
and satisfy every clean sequent derivable from `axs`. -/
def DerivModel (axs : List (List Term × Term)) (F : Frame) : Prop :=
  (∀ φ, (F.setFvar φ).Comp) ∧
    ∀ φ hs c, Deriv axs hs c → CleanSeq hs c → GSeqTrue (F.setFvar φ) hs c

theorem derivModel_reindex {axs : List (List Term × Term)} {F : Frame}
    (hF : DerivModel axs F) (σ : String → HolType) : DerivModel axs (F.reindex σ) := by
  refine ⟨?_, ?_⟩
  · intro φ Γ body bty cod wb ρ
    have h := hF.1 (pullVal F σ φ) (Γ.map (tySubst σ)) _ (tySubst σ bty) (tySubst σ cod)
      (instWtR σ (fvSubstWt renameMap wb)) (gEnvInst σ Γ ρ)
    have he : (fun v => den ((F.reindex σ).setFvar φ)
          (gEnvWith (D := (F.reindex σ).D) bty v ρ) wb) =
        (fun v => den (F.setFvar (pullVal F σ φ))
          (gEnvWith (D := F.D) (tySubst σ bty) v (gEnvInst σ Γ ρ))
          (instWtR σ (fvSubstWt renameMap wb))) := by
      funext v
      exact den_reindex_setFvar F σ φ wb (gEnvWith (D := (F.reindex σ).D) bty v ρ)
    exact he ▸ h
  · intro φ hs c d hcl
    have hiff : ∀ t, IsBool t → (GHolds ((F.reindex σ).setFvar φ) t ↔
        GHolds (F.setFvar (pullVal F σ φ)) (tmTySubst σ (fvSubst renameMap t))) := by
      intro t ⟨w⟩
      rw [gHolds_of_wt _ w, gHolds_of_wt _ (instWtR σ (fvSubstWt renameMap w))]
      have := den_reindex_setFvar F σ φ w ()
      show F.truth (den ((F.reindex σ).setFvar φ) (Γ := []) () w) ↔ _
      rw [this]
      rfl
    obtain ⟨hc, hb⟩ := deriv_wt d
    have hclean : ∀ t, IsBool t → CleanTm t → CleanTm (tmTySubst σ (fvSubst renameMap t)) :=
      fun t ⟨w⟩ ht => clean_tySubst σ (fvSubstWt renameMap w)
        (clean_fvSubst renameMap renameMap_clean w ht)
    have d' := Deriv.instTy _ _ σ (Deriv.instTm _ _ renameMap d)
    have hcl' : CleanSeq ((hs.map (fvSubst renameMap)).map (tmTySubst σ))
        (tmTySubst σ (fvSubst renameMap c)) := by
      refine ⟨hclean c hc hcl.1, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hclean z (hb z hz) (hcl.2 z hz)
    intro hh
    refine (hiff c hc).mpr (hF.2 _ _ _ d' hcl' ?_)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact (hiff z (hb z hz)).mp (hh z hz)

/-- The general models of `axs`, as a class. -/
def derivClass (axs : List (List Term × Term)) : FClass where
  mem := DerivModel axs
  inst := fun F σ hF =>
    ⟨F.reindex σ, derivModel_reindex hF σ, fun _ ⟨w⟩ => gHolds_instTy F σ w⟩
  setFvar := fun _ _ hF => ⟨fun φ => hF.1 φ, fun φ => hF.2 φ⟩
  comp := fun F hF => hF.1 F.fvar

/-- A member satisfies every clean axiom. -/
theorem derivClass_ax {axs : List (List Term × Term)} {F : Frame} (hF : DerivModel axs F)
    {hs : List Term} {c : Term} (h : (hs, c) ∈ axs) (hc : IsBool c)
    (hb : ∀ x, x ∈ hs → IsBool x) (hcl : CleanSeq hs c) : GSeqTrue F hs c :=
  hF.2 F.fvar hs c (Deriv.ax hs c h hc hb) hcl

end PanZk.HolMeta
