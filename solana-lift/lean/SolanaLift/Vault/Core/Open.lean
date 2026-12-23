-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Port

/-! # A vault begins as the model's -/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {name : Dg}

/-- **An accepted opening is the model's beginning**: no entries, no exits, and lamports that are all rent. -/
theorem open_acts {p q : Pic} {k : Nat} (h6 : p.r6 = ia k) (hk : k < 2 ^ 28) (after : 4702 ≤ k) (h : openF.on callsOn p = .ok q) :
    ClockAt p.inp A1 ∧ ∃ P, Since H Q N name (p.inp (dat A1)).toNat P ∧ Holds P (q.inp (lamports V)) (vw q.inp) ∧ P.v.root = dgF p.inp (k + 2) ∧
      (∀ i, i < 4 → q.inp (v (8 + i)) = p.inp (k + (6 + i)) ∧ q.inp (v (12 + i)) = p.inp (k + (10 + i)) ∧ q.inp (v (16 + i)) = p.inp (k + (14 + i))) := by
  unfold openF at h
  simp only [on_append] at h
  obtain ⟨r, h1, s, h2, h⟩ := h
  unfold openChecks shape mine sameX isClock at h1
  places at h1
  take_apart [] at h1
  subst h1
  unfold openNames at h2
  places at h2
  take_apart [] at h2
  obtain ⟨g, hg⟩ : ∃ g, s.inp = g := ⟨_, rfl⟩
  have names : ∀ i, i < 4 → g (16 + i) = p.inp (k + (2 + i)) ∧ g (20 + i) = p.inp (k + (6 + i)) ∧ g (24 + i) = p.inp (k + (10 + i)) ∧ g (28 + i) = p.inp (k + (14 + i)) := fun i hi => by
    subst hg h2
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> far [Nat.reduceAdd]
  have rest : ∀ i, i < 16 ∨ 32 ≤ i → g i = p.inp i := fun i hi => by subst hg h2; far []
  have s6 : s.r6 = p.r6 := by subst h2; rfl
  have h6' : s.r6 = ia k := s6.trans h6
  clear h2
  unfold openNumbers at h
  places at h
  take_apart [] at h
  subst h
  rw [hg]
  have w18 : (g (k + 18)).toNat ≤ (UInt64.ofNat (2 ^ 26)).toNat ∧ (g (k + 19)).toNat ≤ (UInt64.ofNat (2 ^ 26)).toNat ∧ (g (k + 20)).toNat ≤ (UInt64.ofNat (2 ^ 26)).toNat := by
    rw [rest _ (by omega), rest _ (by omega), rest _ (by omega)]
    exact ⟨by assumption, by assumption, by assumption⟩
  have now62 : (g 3416).toNat < (UInt64.ofNat (2 ^ 62)).toNat := by rw [rest _ (by omega)]; assumption
  have big : ∀ i, i ≤ 62 → (UInt64.ofNat (2 ^ i)).toNat = 2 ^ i := fun i hi => by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [big 26 (by decide)] at w18
  rw [big 62 (by decide)] at now62
  have e1 : (p.inp 3416).toNat = (g 3416).toNat := by rw [rest _ (by omega)]
  refine ⟨clockAt (by assumption) (by assumption) (by assumption) (by assumption), _,
    .opened (dgF p.inp (k + 2)) (p.inp 3416).toNat (g (k + 19)).toNat (g (k + 20)).toNat (g (k + 18)).toNat 0, ?_, rfl, fun i hi => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, fun i to m t _ hd => by simp at hd⟩
    all_goals (try unfold vw)
    all_goals (try places)
    · far []
    · far []; rfl
    · far []; rfl
    · far []; simp
    · refine dgF_congr fun i hi => ?_
      far []
      rw [show 12 + (4 + i) = 16 + i by omega, (names i hi).1]; congr 1; omega
    · far []
    · far []
    · far []
    · far []; exact w18
    · far []; exact e1.symm
    · far []; exact now62
    · far []; rfl
    · far []; rfl
    · far []; rfl
    · far []; decide
    · far []; rfl
    · far []; rfl
    · far []; rfl
    · simp
  · places
    have := names i hi
    far []
    simp only [← Nat.add_assoc, Nat.reduceAdd] at this ⊢
    exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩

#assert_std_axioms open_acts

end SolanaLift.Vault.Core
