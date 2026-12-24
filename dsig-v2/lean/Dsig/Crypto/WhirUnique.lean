-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.WhirFold

/-!
# `Dsig.Crypto.WhirUnique` — within half the distance there is one codeword

`listBound_unique`: on `n` distinct points, when `n + D ≤ 2 A`, at most one coefficient list of `D`
entries agrees with a word on `A` points: two such lists agree with each other on at least
`2 A - n ≥ D` points, so they are equal (`eq_of_evals`). This is the list bound `ListBound … 1`
that `Dsig.Crypto.WhirRbr.Prox` asks for in the unique-decoding regime.
-/

namespace Dsig.Crypto.Whir

open Dsig.Piop CommRingOps LawfulCommRing UniPoly

set_option autoImplicit false

variable {F : Type} [LawfulField F] [DecidableEq F]

/-- Two predicates that each hold on many members of a list hold together on many. -/
theorem countP_and_ge {α : Type} (p q : α → Bool) : ∀ l : List α,
    l.countP p + l.countP q ≤ l.length + l.countP (fun x => p x && q x)
  | [] => by simp
  | a :: l => by
    have ih := countP_and_ge p q l
    simp only [List.countP_cons, List.length_cons]
    cases hp : p a <;> cases hq : q a <;> simp <;> omega

/-- **Unique decoding.** On `n` distinct points with `n + D ≤ 2 A`, the codewords of `D`
coefficients within agreement `A` of any word number at most one. -/
theorem listBound_unique (w : F) (n : Nat) (hinj : PtsInj w n) (D A : Nat) (hD : 1 ≤ D)
    (h : n + D ≤ 2 * A) : ListBound w n D A 1 := by
  intro f
  by_cases hex : ∃ u : List F, u.length = D ∧ A ≤ agree w n f u
  · obtain ⟨u0, hu0, ha0⟩ := hex
    refine ⟨[u0], Nat.le_refl _, fun u hu ha => ?_⟩
    rw [List.mem_singleton]
    apply eq_of_evals w n hinj D hD u u0 hu hu0
    have hc := countP_and_ge (fun j => decide (f j = evalCoeffs u (ringPow w j)))
      (fun j => decide (f j = evalCoeffs u0 (ringPow w j))) (List.range n)
    rw [List.length_range] at hc
    have hmono : (List.range n).countP (fun j => decide (f j = evalCoeffs u (ringPow w j))
          && decide (f j = evalCoeffs u0 (ringPow w j)))
        ≤ (List.range n).countP fun j => decide (evalCoeffs u (ringPow w j) = evalCoeffs u0 (ringPow w j)) := by
      apply List.countP_mono_left
      intro j _ hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
      rw [← hp.1, ← hp.2]
    unfold agree at ha ha0
    omega
  · exact ⟨[], Nat.zero_le _, fun u hu ha => absurd ⟨u, hu, ha⟩ hex⟩

#assert_std_axioms listBound_unique

end Dsig.Crypto.Whir
