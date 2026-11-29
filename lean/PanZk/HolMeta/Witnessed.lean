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

/-!
## All the witness axioms
-/

/-- Every free variable's name has fewer than `L` components. -/
def ShortNames (L : Nat) (t : Term) : Prop :=
  leafAll (fun _ _ _ => True) (fun n _ => n.comps.length < L) (fun _ => True) t

theorem fresh_of_short {L : Nat} {t : Term} (h : ShortNames L t) {name : OTName}
    (hL : L ≤ name.comps.length) (ty : HolType) : fvFree name ty t :=
  leafAll_mono (fun _ _ _ h => h)
    (fun n _ hn hc => by
      rw [hc.1] at hn
      omega)
    (fun _ h => h) t h

theorem WKey.bodies_short (k : WKey) : ShortNames k.lvl k.b₁ ∧ ShortNames k.lvl k.b₂ := by
  have h := fvName_lt k.tm k.lvl (Nat.le_refl _)
  simp only [WKey.tm, WKey.f, WKey.g, mkAbsT, leafAll, true_and] at h
  exact h

theorem fvFree_wAx {N : Nat} {k : WKey} {c : OTName} {ty : HolType}
    (h₁ : fvFree c ty k.b₁) (h₂ : fvFree c ty k.b₂) (hne : ¬ (wName N k = c ∧ k.bty = ty)) :
    fvFree c ty (wAx N k) := by
  simp only [fvFree, not_and] at h₁ h₂
  rw [not_and] at hne
  simp [fvFree, wAx, neg, wA, wB, semEqTerm, mkAppT, mkAbsT, WKey.f, WKey.g, tmF, tmT, constT,
    idBool', leafAll, wVar]
  exact ⟨⟨⟨h₁, hne⟩, h₂, hne⟩, h₁, h₂⟩

section All

variable {axs : List (List Term × Term)} {H₀ : Term → Prop} {N : Nat}

/-- The starting theory with the witness axioms of level below `n`. -/
def wStage (H₀ : Term → Prop) (N n : Nat) : Term → Prop :=
  fun x => H₀ x ∨ ∃ k : WKey, k.Valid ∧ k.lvl < n ∧ x = wAx N k

/-- The witness variable of `k` is fresh for the axiom of a different pair
that is no longer. -/
theorem wName_fresh_wAx {k k' : WKey} (hle : k'.lvl ≤ k.lvl) (hne : k' ≠ k) :
    fvFree (wName N k) k.bty (wAx N k') := by
  have hb := k'.bodies_short
  have hlen : k'.lvl ≤ (wName N k).comps.length := by
    rw [wName_length]
    omega
  exact fvFree_wAx (fresh_of_short hb.1 hlen _) (fresh_of_short hb.2 hlen _)
    (fun hc => hne (wName_inj hc.1))

theorem wName_fresh_self (k : WKey) :
    fvFree (wName N k) k.bty k.b₁ ∧ fvFree (wName N k) k.bty k.b₂ := by
  have hb := k.bodies_short
  have hlen : k.lvl ≤ (wName N k).comps.length := by
    rw [wName_length]
    omega
  exact ⟨fresh_of_short hb.1 hlen _, fresh_of_short hb.2 hlen _⟩

variable (hdne : HasDNE axs) (hN : ∀ h, H₀ h → ShortNames N h)

include hdne hN in
theorem wStage_add (n : Nat) (hcon : Consistent axs (wStage H₀ N n)) :
    ∀ ks : List WKey, (∀ k, k ∈ ks → k.Valid ∧ k.lvl = n) →
      Consistent axs (fun x => wStage H₀ N n x ∨ ∃ k, k ∈ ks ∧ x = wAx N k) := by
  intro ks
  induction ks with
  | nil =>
    intro _ hp
    exact hcon (hp.mono fun x hx => hx.elim id (fun ⟨_, hk, _⟩ => by cases hk))
  | cons k ks ih =>
    intro hks
    have ih' := ih (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk'))
    by_cases hmem : k ∈ ks
    · intro hp
      refine ih' (hp.mono fun x hx => hx.elim Or.inl ?_)
      rintro ⟨k', hk', rfl⟩
      cases hk' with
      | head => exact Or.inr ⟨k, hmem, rfl⟩
      | tail _ h => exact Or.inr ⟨k', h, rfl⟩
    · obtain ⟨hkv, hkl⟩ := hks k List.mem_cons_self
      have hself := wName_fresh_self (N := N) k
      have hfresh : ∀ h, (wStage H₀ N n h ∨ ∃ k', k' ∈ ks ∧ h = wAx N k') →
          fvFree (wName N k) k.bty h := by
        intro h hh
        rcases hh with (h0 | ⟨k', _, hlt, rfl⟩) | ⟨k', hk', rfl⟩
        · exact fresh_of_short (hN h h0) (by rw [wName_length]; omega) _
        · exact wName_fresh_wAx (by omega) (fun he => by subst he; omega)
        · exact wName_fresh_wAx
            (by have := (hks k' (List.mem_cons_of_mem _ hk')).2; omega)
            (fun he => hmem (he ▸ hk'))
      have hc := witnessAx_consistent hdne ih' hkv hfresh hself.1 hself.2
      intro hp
      refine hc (hp.mono fun x hx => ?_)
      rcases hx with h | ⟨k', hk', rfl⟩
      · exact Or.inl (Or.inl h)
      · cases hk' with
        | head => exact Or.inr rfl
        | tail _ h => exact Or.inl (Or.inr ⟨k', h, rfl⟩)

include hdne hN in
theorem wStage_consistent (hcon : Consistent axs H₀) :
    ∀ n, Consistent axs (wStage H₀ N n) := by
  intro n
  induction n with
  | zero =>
    intro hp
    exact hcon (hp.mono fun x hx => hx.elim id (fun ⟨_, _, hlt, _⟩ => by omega))
  | succ n ih =>
    intro ⟨hs, hh, d⟩
    have hex : ∀ l : List Term, (∀ h, h ∈ l → wStage H₀ N (n + 1) h) →
        ∃ ks : List WKey, (∀ k, k ∈ ks → k.Valid ∧ k.lvl = n) ∧
          ∀ h, h ∈ l → wStage H₀ N n h ∨ ∃ k, k ∈ ks ∧ h = wAx N k := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨[], fun _ h => (by cases h), fun _ h => (by cases h)⟩
      | cons a l ihl =>
        intro hl
        obtain ⟨ks, hks, hcov⟩ := ihl (fun h hm => hl h (List.mem_cons_of_mem _ hm))
        rcases hl a List.mem_cons_self with h0 | ⟨k, hkv, hlt, rfl⟩
        · refine ⟨ks, hks, ?_⟩
          intro h hm
          cases hm with
          | head => exact Or.inl (Or.inl h0)
          | tail _ hm => exact hcov h hm
        · by_cases hl' : k.lvl < n
          · refine ⟨ks, hks, ?_⟩
            intro h hm
            cases hm with
            | head => exact Or.inl (Or.inr ⟨k, hkv, hl', rfl⟩)
            | tail _ hm => exact hcov h hm
          · refine ⟨k :: ks, ?_, ?_⟩
            · intro k' hk'
              cases hk' with
              | head => exact ⟨hkv, by omega⟩
              | tail _ h => exact hks k' h
            · intro h hm
              cases hm with
              | head => exact Or.inr ⟨k, List.mem_cons_self, rfl⟩
              | tail _ hm =>
                exact (hcov h hm).elim Or.inl
                  (fun ⟨k', hk', he⟩ => Or.inr ⟨k', List.mem_cons_of_mem _ hk', he⟩)
    obtain ⟨ks, hks, hcov⟩ := hex hs hh
    exact wStage_add hdne hN n ih ks hks ⟨hs, hcov, d⟩

include hdne hN in
/-- The starting theory with every witness axiom is consistent. -/
theorem witnessAll_consistent (hcon : Consistent axs H₀) :
    Consistent axs (fun x => H₀ x ∨ ∃ k : WKey, k.Valid ∧ x = wAx N k) := by
  intro ⟨hs, hh, d⟩
  have hex : ∀ l : List Term, (∀ h, h ∈ l → H₀ h ∨ ∃ k : WKey, k.Valid ∧ h = wAx N k) →
      ∃ n, ∀ h, h ∈ l → wStage H₀ N n h := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨0, fun _ h => (by cases h)⟩
    | cons a l ihl =>
      intro hl
      obtain ⟨n, hn⟩ := ihl (fun h hm => hl h (List.mem_cons_of_mem _ hm))
      have hmono : ∀ m, n ≤ m → ∀ h, h ∈ l → wStage H₀ N m h := by
        intro m hm h hh'
        rcases hn h hh' with h0 | ⟨k, hkv, hlt, he⟩
        · exact Or.inl h0
        · exact Or.inr ⟨k, hkv, by omega, he⟩
      rcases hl a List.mem_cons_self with h0 | ⟨k, hkv, rfl⟩
      · refine ⟨n, ?_⟩
        intro h hm
        cases hm with
        | head => exact Or.inl h0
        | tail _ hm => exact hn h hm
      · refine ⟨max n (k.lvl + 1), ?_⟩
        intro h hm
        cases hm with
        | head => exact Or.inr ⟨k, hkv, by omega, rfl⟩
        | tail _ hm => exact hmono _ (by omega) h hm
  obtain ⟨n, hn⟩ := hex hs hh
  exact wStage_consistent hdne hN hcon n ⟨hs, hn, d⟩

include hdne hN in
/-- A consistent theory extends to a maximal consistent set that contains
every witness axiom. -/
theorem exists_witnessed (hcon : Consistent axs H₀) :
    ∃ M, Consistent axs M ∧ (∀ x, H₀ x → M x) ∧
      (∀ t, Consistent axs (fun y => M y ∨ y = t) → M t) ∧
      ∀ k : WKey, k.Valid → M (wAx N k) := by
  obtain ⟨M, hM, hsub, hmax⟩ := lindenbaum axs _ (witnessAll_consistent hdne hN hcon)
  exact ⟨M, hM, fun x hx => hsub x (Or.inl hx), hmax, fun k hk => hsub _ (Or.inr ⟨k, hk, rfl⟩)⟩

end All

/-- In a maximal consistent set with the witness axioms, two abstractions
are equal when their bodies are equal at the witness. -/
theorem witnessed_xi {axs : List (List Term × Term)} {M : Term → Prop} {N : Nat}
    (hcon : Consistent axs M)
    (hmax : ∀ t, Consistent axs (fun y => M y ∨ y = t) → M t)
    (hW : ∀ k : WKey, k.Valid → M (wAx N k)) {k : WKey} (hk : k.Valid)
    (hA : M (wA N k)) : M (wB k) := by
  obtain ⟨wa⟩ := wt_wA (N := N) hk
  obtain ⟨wb⟩ := wt_wB hk
  cases maxCon_decides hcon hmax wb with
  | inl h => exact h
  | inr hnB =>
    have hnA : M (neg (wA N k)) := maxCon_closed hcon hmax
      (proves_eqMp (proves_sym (proves_assume (wt_wAx hk) (hW k hk)))
        (proves_assume ⟨wtNeg wb⟩ hnB))
    exact (maxCon_not_both hcon wa hA hnA).elim

end PanZk.HolMeta
