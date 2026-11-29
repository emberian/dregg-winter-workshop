import PanZk.HolMeta.Consistent

/-!
The Henkin witness step.

A term model needs abstraction to be well defined on classes: when two
bodies agree at every argument, the two abstractions must be equal in the
theory. A witness for a pair of abstractions that the theory holds unequal
is a fresh variable at which their bodies are held unequal.
`witness_consistent` says adding such a witness keeps a theory consistent.

Two hypotheses are visible in the statement.

* The theory proves double negation elimination (`HasDNE`). From the
  witness's inconsistency this proof gets that the bodies are not unequal
  at the fresh variable, and uses the hypothesis to make them equal. That
  the ten rules do not derive it themselves is not proved here.
* The bodies carry no interned identifiers (`IdZero`). Abstracting the
  fresh variable again must give back the bodies exactly, and it does not
  restore an identifier: `close_open_needs_idZero`.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-- `t = F`. -/
def neg (t : Term) : Term := semEqTerm t tmF bTy

def wtNeg {t : Term} (w : Wt [] t bTy) : Wt [] (neg t) bTy := wtSemEq w wtF

/-- The theory eliminates double negation. -/
def HasDNE (axs : List (List Term × Term)) : Prop :=
  ∀ (H : Term → Prop) (t : Term), IsBool t → Proves axs H (neg (neg t)) → Proves axs H t

/-- The double negation axiom: `¬¬p ⊢ p` for a boolean variable `p`. -/
def dneVar : Term := .mk 0 (.fvar ⟨["p"]⟩ bTy)

def dneAxiom : List Term × Term := ([neg (neg dneVar)], dneVar)

theorem fvSubst_tmF (θ : FvMap) : fvSubst θ tmF = tmF := by
  simp [tmF, tmT, constT, idBool', semEqTerm, mkAbsT, fvSubst]

/-- A theory with the double negation axiom eliminates double negation at
every boolean term. The theory is assumed to contain it. It is not derived
here from Hilbert choice and extensionality. -/
theorem hasDNE_of_axiom {axs : List (List Term × Term)} (h : dneAxiom ∈ axs) :
    HasDNE axs := by
  intro H t ⟨wt⟩ hnn
  have wp : Wt [] dneVar bTy := Wt.fvar [] _ _ 0
  have d₀ : Deriv axs [neg (neg dneVar)] dneVar :=
    Deriv.ax _ _ h ⟨wp⟩ (fun x hx => by
      simp only [List.mem_singleton] at hx
      exact hx ▸ ⟨wtNeg (wtNeg wp)⟩)
  let θ : FvMap := fun n ty =>
    if hk : n = ⟨["p"]⟩ ∧ ty = bTy then some ⟨t, hk.2 ▸ wt⟩ else none
  have hθ : fvSubst θ dneVar = t := by
    have : θ ⟨["p"]⟩ bTy = some ⟨t, wt⟩ := dif_pos ⟨rfl, rfl⟩
    simp only [dneVar, fvSubst, this]
  have d₁ := Deriv.instTm _ _ θ d₀
  have hneg : fvSubst θ (neg (neg dneVar)) = neg (neg t) := by
    have e₁ : ∀ u, fvSubst θ (neg u) = neg (fvSubst θ u) := by
      intro u
      show fvSubst θ (Term.mk 0 (.app (Term.mk 0 (.app (eqConst bTy) u
        (arrowAt 0 bTy (boolAt 0)))) tmF (boolAt 0))) = _
      simp only [fvSubst, eqConst, fvSubst_tmF]
      rfl
    rw [e₁, e₁, hθ]
  simp only [List.map, hneg, hθ] at d₁
  exact proves_cut hnn ⟨_, fun x hx => (by
    simp only [List.mem_singleton] at hx
    exact Or.inr hx), d₁⟩

/-- Every term node has identifier zero. -/
def IdZero : Term → Prop
  | .mk id (.const _ _ _) => id = 0
  | .mk id (.fvar _ _) => id = 0
  | .mk id (.bvar _ _) => id = 0
  | .mk id (.app f a _) => id = 0 ∧ IdZero f ∧ IdZero a
  | .mk id (.abs _ body _) => id = 0 ∧ IdZero body

/-- Substituting a fresh variable for the outermost index and closing it
again gives the term back. -/
theorem close_open (c : OTName) (bty : HolType) :
    {Γ : List HolType} → {t : Term} → {τ : HolType} → Wt Γ t τ →
    ∀ (Γi : List HolType), Γ = Γi ++ [bty] → fvFree c bty t → IdZero t →
    closeFv Γi.length c bty (termSubst Γi.length (.mk 0 (.fvar c bty)) t) = t
  | _, _, _, .bvar _ i ty id h, Γi, hΓ, _, hz => by
    subst hΓ
    simp only [IdZero] at hz
    subst hz
    have hlen := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    by_cases hi : i = Γi.length
    · have hty : ty = bty := get_length_eq Γi bty [] hi h
      subst hi hty
      simp [termSubst, closeFv]
    · have hlt : ¬ Γi.length < i := by omega
      simp [termSubst, closeFv, hi, hlt]
  | _, _, _, .fvar _ n ty id, _, _, hf, hz => by
    simp only [fvFree, leafAll] at hf
    simp [termSubst, closeFv, hf]
  | _, _, _, .const _ _ _ _ _, _, _, _, _ => by
    simp [termSubst, closeFv]
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, Γi, hΓ, hf, hz => by
    simp only [fvFree, leafAll] at hf
    simp only [IdZero] at hz
    simp only [termSubst, closeFv, close_open c bty wf Γi hΓ hf.1 hz.2.1,
      close_open c bty wa Γi hΓ hf.2 hz.2.2]
  | _, _, _, .abs _ _ bty' _ _ _ wb, Γi, hΓ, hf, hz => by
    simp only [fvFree, leafAll] at hf
    simp only [IdZero] at hz
    have ih := close_open c bty wb (bty' :: Γi) (by rw [hΓ]; rfl) hf.2 hz.2
    simp only [List.length_cons] at ih
    simp only [termSubst, closeFv, ih]

/-- Without `IdZero` the round trip changes the term: the index comes back
with the variable's identifier, not its own. -/
theorem close_open_needs_idZero :
    closeFv 0 ⟨["c"]⟩ bTy (termSubst 0 (.mk 0 (.fvar ⟨["c"]⟩ bTy)) (.mk 5 (.bvar 0 bTy))) ≠
      .mk 5 (.bvar 0 bTy) := by
  simp [termSubst, closeFv]

section Witness

variable {axs : List (List Term × Term)} {H : Term → Prop}

/-- Adding a witness for two abstractions the theory holds unequal keeps it
consistent. `c` is fresh for the theory and for both bodies. -/
theorem witness_consistent (hdne : HasDNE axs) (hcon : Consistent axs H)
    {bty cod : HolType} {b₁ b₂ : Term} (w₁ : Wt [bty] b₁ cod) (w₂ : Wt [bty] b₂ cod)
    (hz₁ : IdZero b₁) (hz₂ : IdZero b₂) (c : OTName)
    (hfresh : ∀ h, H h → fvFree c bty h) (hf₁ : fvFree c bty b₁) (hf₂ : fvFree c bty b₂)
    (hne : Proves axs H (neg (semEqTerm (mkAbsT bty b₁ cod) (mkAbsT bty b₂ cod)
      (arrowAt 0 bty cod)))) :
    Consistent axs (fun x => H x ∨ x = neg (semEqTerm
      (mkAppT (mkAbsT bty b₁ cod) (.mk 0 (.fvar c bty)) cod)
      (mkAppT (mkAbsT bty b₂ cod) (.mk 0 (.fvar c bty)) cod) cod)) := by
  intro hF
  have wc : Wt [] (Term.mk 0 (.fvar c bty)) bty := Wt.fvar [] c bty 0
  have wf₁ : Wt [] (mkAbsT bty b₁ cod) (arrowAt 0 bty cod) := Wt.abs [] b₁ bty cod 0 0 w₁
  have wf₂ : Wt [] (mkAbsT bty b₂ cod) (arrowAt 0 bty cod) := Wt.abs [] b₂ bty cod 0 0 w₂
  have wA : Wt [] (semEqTerm (mkAppT (mkAbsT bty b₁ cod) (.mk 0 (.fvar c bty)) cod)
      (mkAppT (mkAbsT bty b₂ cod) (.mk 0 (.fvar c bty)) cod) cod) bTy :=
    wtSemEq (Wt.app [] _ _ bty cod 0 0 wf₁ wc) (Wt.app [] _ _ bty cod 0 0 wf₂ wc)
  -- the theory proves the bodies are not unequal at `c`, hence equal
  have hnn : Proves axs H (neg (neg (semEqTerm
      (mkAppT (mkAbsT bty b₁ cod) (.mk 0 (.fvar c bty)) cod)
      (mkAppT (mkAbsT bty b₂ cod) (.mk 0 (.fvar c bty)) cod) cod))) :=
    proves_deduct (proves_exFalso (wtNeg wA) (proves_assume ⟨wtF⟩ (Or.inr rfl))) hF
  have hA := hdne H _ ⟨wA⟩ hnn
  have hβ₁ : Proves axs H (semEqTerm (mkAppT (mkAbsT bty b₁ cod) (.mk 0 (.fvar c bty)) cod)
      (termSubst 0 (.mk 0 (.fvar c bty)) b₁) cod) :=
    ⟨[], fun _ h => (by cases h), Deriv.beta bty b₁ cod _ ⟨w₁⟩ ⟨wc⟩⟩
  have hβ₂ : Proves axs H (semEqTerm (mkAppT (mkAbsT bty b₂ cod) (.mk 0 (.fvar c bty)) cod)
      (termSubst 0 (.mk 0 (.fvar c bty)) b₂) cod) :=
    ⟨[], fun _ h => (by cases h), Deriv.beta bty b₂ cod _ ⟨w₂⟩ ⟨wc⟩⟩
  obtain ⟨hs, hh, d⟩ := proves_trans (proves_trans (proves_sym hβ₁) hA) hβ₂
  -- abstract the fresh variable
  have dabs := Deriv.absThm hs _ _ cod c bty d (fun h hm => hfresh h (hh h hm))
  have e₁ : closeFv 0 c bty (termSubst 0 (.mk 0 (.fvar c bty)) b₁) = b₁ :=
    close_open c bty w₁ [] rfl hf₁ hz₁
  have e₂ : closeFv 0 c bty (termSubst 0 (.mk 0 (.fvar c bty)) b₂) = b₂ :=
    close_open c bty w₂ [] rfl hf₂ hz₂
  rw [e₁, e₂] at dabs
  exact hcon (proves_eqMp hne ⟨hs, hh, dabs⟩)

end Witness

end PanZk.HolMeta
