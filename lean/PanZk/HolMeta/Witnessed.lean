import PanZk.HolMeta.Witness
import PanZk.HolMeta.Ser

/-!
A maximal consistent set with witnesses.

For every pair of abstraction bodies there is a witness axiom
`¬(f c = g c) = ¬(f = g)`, where `f` and `g` are the two abstractions and
`c` is a variable named by the serialization of the pair behind a padding.
The name is longer than every name in the pair, and the padding makes it
longer than every name in the starting theory, so it is fresh.

Adding one witness axiom to a consistent theory that eliminates double
negation keeps it consistent (`witnessAx_consistent`). Adding all of them
does too: a derivation uses finitely many, and they can be added in order
of the length of their serialization, since a witness variable only occurs
in axioms of strictly longer pairs. Lindenbaum's lemma then gives a maximal
consistent set that contains every witness axiom, and in it two
abstractions are equal as soon as their bodies are equal at the witness.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-- A pair of abstraction bodies with their binder and result types. -/
structure WKey where
  bty : HolType
  cod : HolType
  b₁ : Term
  b₂ : Term

def WKey.Valid (k : WKey) : Prop :=
  Nonempty (Wt [k.bty] k.b₁ k.cod) ∧ Nonempty (Wt [k.bty] k.b₂ k.cod) ∧
    IdZero k.b₁ ∧ IdZero k.b₂

def WKey.f (k : WKey) : Term := mkAbsT k.bty k.b₁ k.cod

def WKey.g (k : WKey) : Term := mkAbsT k.bty k.b₂ k.cod

/-- The pair packed into one term, for naming. -/
def WKey.tm (k : WKey) : Term := .mk 0 (.app k.f k.g k.cod)

theorem WKey.tm_inj {k k' : WKey} (h : k.tm = k'.tm) : k = k' := by
  obtain ⟨a, b, c, d⟩ := k
  obtain ⟨a', b', c', d'⟩ := k'
  simp only [WKey.tm, WKey.f, WKey.g, mkAbsT, Term.mk.injEq, TKind.app.injEq,
    TKind.abs.injEq, true_and] at h
  obtain ⟨⟨h₁, h₂, _⟩, ⟨_, h₃, _⟩, h₄⟩ := h
  subst h₁ h₂ h₃ h₄
  rfl

def WKey.lvl (k : WKey) : Nat := (serTm k.tm).length

def wName (N : Nat) (k : WKey) : OTName := ⟨List.replicate N "w" ++ serTm k.tm⟩

theorem wName_length (N : Nat) (k : WKey) : (wName N k).comps.length = N + k.lvl := by
  simp [wName, WKey.lvl]

theorem wName_inj {N : Nat} {k k' : WKey} (h : wName N k = wName N k') : k = k' := by
  simp only [wName, OTName.mk.injEq] at h
  exact WKey.tm_inj (serTm_inj (List.append_cancel_left h))

def wVar (N : Nat) (k : WKey) : Term := .mk 0 (.fvar (wName N k) k.bty)

/-- `f c = g c`. -/
def wA (N : Nat) (k : WKey) : Term :=
  semEqTerm (mkAppT k.f (wVar N k) k.cod) (mkAppT k.g (wVar N k) k.cod) k.cod

/-- `f = g`. -/
def wB (k : WKey) : Term := semEqTerm k.f k.g (arrowAt 0 k.bty k.cod)

/-- The witness axiom `¬(f c = g c) = ¬(f = g)`. -/
def wAx (N : Nat) (k : WKey) : Term := semEqTerm (neg (wA N k)) (neg (wB k)) bTy

section Typing

variable {N : Nat} {k : WKey}

theorem wt_wA (hk : k.Valid) : Nonempty (Wt [] (wA N k) bTy) := by
  obtain ⟨⟨w₁⟩, ⟨w₂⟩, _, _⟩ := hk
  exact ⟨wtSemEq
    (Wt.app [] _ _ k.bty k.cod 0 0 (Wt.abs [] k.b₁ k.bty k.cod 0 0 w₁) (Wt.fvar [] _ _ 0))
    (Wt.app [] _ _ k.bty k.cod 0 0 (Wt.abs [] k.b₂ k.bty k.cod 0 0 w₂) (Wt.fvar [] _ _ 0))⟩

theorem wt_wB (hk : k.Valid) : Nonempty (Wt [] (wB k) bTy) := by
  obtain ⟨⟨w₁⟩, ⟨w₂⟩, _, _⟩ := hk
  exact ⟨wtSemEq (Wt.abs [] k.b₁ k.bty k.cod 0 0 w₁) (Wt.abs [] k.b₂ k.bty k.cod 0 0 w₂)⟩

theorem wt_wAx (hk : k.Valid) : Nonempty (Wt [] (wAx N k) bTy) := by
  obtain ⟨wa⟩ := wt_wA (N := N) hk
  obtain ⟨wb⟩ := wt_wB hk
  exact ⟨wtSemEq (wtNeg wa) (wtNeg wb)⟩

end Typing

section One

variable {axs : List (List Term × Term)} {H : Term → Prop}

/-- If the bodies are provably equal at a fresh variable, the abstractions
are provably equal. -/
theorem proves_wB_of_wA {N : Nat} {k : WKey} (hk : k.Valid)
    (hfresh : ∀ h, H h → fvFree (wName N k) k.bty h)
    (hf₁ : fvFree (wName N k) k.bty k.b₁) (hf₂ : fvFree (wName N k) k.bty k.b₂)
    (hA : Proves axs H (wA N k)) : Proves axs H (wB k) := by
  obtain ⟨⟨w₁⟩, ⟨w₂⟩, hz₁, hz₂⟩ := hk
  have wc : Wt [] (wVar N k) k.bty := Wt.fvar [] _ _ 0
  have hβ₁ : Proves axs H (semEqTerm (mkAppT k.f (wVar N k) k.cod)
      (termSubst 0 (wVar N k) k.b₁) k.cod) :=
    ⟨[], fun _ h => (by cases h), Deriv.beta k.bty k.b₁ k.cod _ ⟨w₁⟩ ⟨wc⟩⟩
  have hβ₂ : Proves axs H (semEqTerm (mkAppT k.g (wVar N k) k.cod)
      (termSubst 0 (wVar N k) k.b₂) k.cod) :=
    ⟨[], fun _ h => (by cases h), Deriv.beta k.bty k.b₂ k.cod _ ⟨w₂⟩ ⟨wc⟩⟩
  obtain ⟨hs, hh, d⟩ := proves_trans (proves_trans (proves_sym hβ₁) hA) hβ₂
  have dabs := Deriv.absThm hs _ _ k.cod (wName N k) k.bty d (fun h hm => hfresh h (hh h hm))
  have e₁ : closeFv 0 (wName N k) k.bty (termSubst 0 (wVar N k) k.b₁) = k.b₁ :=
    close_open _ k.bty w₁ [] rfl hf₁ hz₁
  have e₂ : closeFv 0 (wName N k) k.bty (termSubst 0 (wVar N k) k.b₂) = k.b₂ :=
    close_open _ k.bty w₂ [] rfl hf₂ hz₂
  rw [e₁, e₂] at dabs
  exact ⟨hs, hh, dabs⟩

/-- Adding one witness axiom, for a fresh variable, keeps a theory that
eliminates double negation consistent. -/
theorem witnessAx_consistent (hdne : HasDNE axs) (hcon : Consistent axs H)
    {N : Nat} {k : WKey} (hk : k.Valid)
    (hfresh : ∀ h, H h → fvFree (wName N k) k.bty h)
    (hf₁ : fvFree (wName N k) k.bty k.b₁) (hf₂ : fvFree (wName N k) k.bty k.b₂) :
    Consistent axs (fun x => H x ∨ x = wAx N k) := by
  intro hF
  obtain ⟨wa⟩ := wt_wA (N := N) hk
  obtain ⟨wb⟩ := wt_wB hk
  have wna := wtNeg wa
  have wnb := wtNeg wb
  have wc : Wt [] (wVar N k) k.bty := Wt.fvar [] _ _ 0
  -- under `f = g`, the axiom holds, so the theory refutes `f = g`
  have hB_F : Proves axs (fun x => H x ∨ x = wB k) tmF := by
    have hBW : Proves axs (fun x => H x ∨ x = wB k) (wAx N k) := by
      refine proves_deduct ?_ ?_
      · exact proves_exFalso wna (proves_eqMp
          (proves_assume ⟨wnb⟩ (Or.inr rfl)) (proves_assume ⟨wb⟩ (Or.inl (Or.inr rfl))))
      · have hA : Proves axs (fun x => (H x ∨ x = wB k) ∨ x = neg (wA N k)) (wA N k) :=
          proves_app (proves_assume ⟨wb⟩ (Or.inl (Or.inr rfl))) (proves_refl wc)
        exact proves_exFalso wnb (proves_eqMp (proves_assume ⟨wna⟩ (Or.inr rfl)) hA)
    exact proves_cut hBW (hF.mono fun x hx => hx.elim (fun h => Or.inl (Or.inl h)) Or.inr)
  have hnB : Proves axs H (neg (wB k)) :=
    proves_deduct (proves_exFalso wb (proves_assume ⟨wtF⟩ (Or.inr rfl))) hB_F
  -- under `¬(f c = g c)`, the axiom holds again, so the theory refutes that too
  have hnA_F : Proves axs (fun x => H x ∨ x = neg (wA N k)) tmF := by
    have hW : Proves axs (fun x => H x ∨ x = neg (wA N k)) (wAx N k) :=
      proves_deduct (proves_assume ⟨wna⟩ (Or.inl (Or.inr rfl)))
        (hnB.mono fun x hx => Or.inl (Or.inl hx))
    exact proves_cut hW (hF.mono fun x hx => hx.elim (fun h => Or.inl (Or.inl h)) Or.inr)
  have hnnA : Proves axs H (neg (neg (wA N k))) :=
    proves_deduct (proves_exFalso wna (proves_assume ⟨wtF⟩ (Or.inr rfl))) hnA_F
  have hA := hdne H _ ⟨wa⟩ hnnA
  exact hcon (proves_eqMp hnB (proves_wB_of_wA hk hfresh hf₁ hf₂ hA))

end One

end PanZk.HolMeta
