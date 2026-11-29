import PanZk.HolMeta.Frame

/-!
Clean terms.

A term is clean when its nodes have identifier zero and every application
and abstraction is at an arrow with identifier zero. These are the terms the
rules build from clean terms, and the erasure of any interned term is one.
Type instantiation keeps a well-typed term clean whatever the substitution,
because it does not touch the arrow an application or abstraction sits at.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

def CleanTm : Term → Prop
  | .mk id (.const _ _ _) => id = 0
  | .mk id (.fvar _ _) => id = 0
  | .mk id (.bvar _ _) => id = 0
  | .mk id (.app f a _) => id = 0 ∧ f.typeOf.id = 0 ∧ CleanTm f ∧ CleanTm a
  | .mk id (.abs _ body ty) => id = 0 ∧ ty.id = 0 ∧ CleanTm body

def CleanSeq (hs : List Term) (c : Term) : Prop :=
  CleanTm c ∧ ∀ h, h ∈ hs → CleanTm h

theorem wt_typeOf : {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty →
    t.typeOf = ty
  | _, _, _, .bvar _ _ _ _ _ => rfl
  | _, _, _, .fvar _ _ _ _ => rfl
  | _, _, _, .const _ _ _ _ _ => rfl
  | _, _, _, .app _ _ _ _ _ _ _ _ _ => rfl
  | _, _, _, .abs _ _ _ _ _ _ _ => rfl

theorem clean_tySubst (σ : String → HolType) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty → CleanTm t →
    CleanTm (tmTySubst σ t)
  | _, _, _, .bvar _ _ _ _ _, h => h
  | _, _, _, .fvar _ _ _ _, h => h
  | _, _, _, .const _ _ _ _ _, h => h
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, h => by
    refine ⟨h.1, ?_, clean_tySubst σ wf h.2.2.1, clean_tySubst σ wa h.2.2.2⟩
    have h₁ := h.2.1
    rw [wt_typeOf wf] at h₁
    rw [wt_typeOf (instWtR σ wf)]
    exact h₁
  | _, _, _, .abs _ _ _ _ _ _ wb, h => ⟨h.1, h.2.1, clean_tySubst σ wb h.2.2⟩

theorem clean_fvSubst (θ : FvMap) (hθ : ∀ n ty p, θ n ty = some p → CleanTm p.1) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty → CleanTm t →
    CleanTm (fvSubst θ t)
  | _, _, _, .bvar _ _ _ _ _, h => h
  | _, _, _, .fvar _ n ty _, h => by
    simp only [fvSubst]
    split
    · rename_i p hp
      exact hθ n ty p hp
    · exact h
  | _, _, _, .const _ _ _ _ _, h => h
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, h => by
    refine ⟨h.1, ?_, clean_fvSubst θ hθ wf h.2.2.1, clean_fvSubst θ hθ wa h.2.2.2⟩
    have h₁ := h.2.1
    rw [wt_typeOf wf] at h₁
    rw [wt_typeOf (fvSubstWt θ wf)]
    exact h₁
  | _, _, _, .abs _ _ _ _ _ _ wb, h => ⟨h.1, h.2.1, clean_fvSubst θ hθ wb h.2.2⟩

end PanZk.HolMeta
