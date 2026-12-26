-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Prelude.OracleComp

/-!
# Why individual completion bounds alone do not suffice

In the finite experiment below a fixed cut has several possible completions.
Each draw either names exactly one escaping completion or has no escape. The
same prepared certificate can be used whenever the boundary key matches.
Without a seal all completions have the same key, and without other terminal
tests there is no further condition on acceptance.

This models the missing hypotheses of Binary Jolt §10.4, Theorem 10.6. It
shows *possible* linear loss. The positive argument uses seals to fix the set
of sessions and independent terminal tests to discount the other sessions.
-/

namespace Dsig.Prelude.FlatContinuations.Unsealed

set_option autoImplicit false

open Dsig.Prelude.CountingGame
open Dsig.Prelude.FinDist
open Dsig.Prelude.OracleComp.QProbAux (lt scaleNat)
open Dsig.Prelude.ProbabilisticRelationalHoare

/-- Fix both neighbouring commitments and the cut throughout the experiment. -/
structure Boundary where
  cut : Nat
  left : Nat
  right : Nat
  deriving DecidableEq

/-- Distinct completion labels stand for distinct seals in the sealed comparison. -/
def matchesKey {n : Nat} (bindSeal : Bool) (prepared : Boundary × Option (Fin n))
    (boundary : Boundary) (i : Fin n) : Bool :=
  decide (prepared = (boundary, if bindSeal then some i else none))

/-- Each of the `n` disjoint escape events has `k` coins. The remaining
`slack` coins give no escape. -/
def completions (n k slack : Nat) (hd : 0 < n * k + slack) : SampleDist (Option (Fin n)) where
  card := n * k + slack
  cardPos := hd
  sample ω :=
    if h : ω.val < n * k then some (finProdSplit (⟨ω.val, h⟩ : Fin (n * k))).1
    else none

/-- A draw contributes only when an escape occurs and the certificate is usable. -/
def accepted {n : Nat} (d : SampleDist (Option (Fin n))) (test : Fin n → Bool) : QProb :=
  ⟨countBad d.card d.sample (fun x => (x.map test).getD false), d.card, d.cardPos⟩

private theorem accepted_eq (n k slack : Nat) (hd : 0 < n * k + slack) (test : Fin n → Bool) :
    accepted (completions n k slack hd) test =
      ⟨qsum n (fun i => if test i then k else 0), n * k + slack, hd⟩ := by
  apply congrArg (fun num => QProb.mk num (n * k + slack) hd)
  simp only [countBad, completions]
  rw [qsum_add_split, qsum_mul_prod]
  simp only [Fin.isLt, dite_true, Option.map_some, Option.getD_some,
    Nat.not_lt_of_ge (Nat.le_add_right _ _), dite_false, Option.map_none, Option.getD_none,
    Bool.false_eq_true, ↓reduceIte, qsum_const, Nat.mul_zero, Nat.add_zero]
  apply qsum_congr
  intro i
  cases h : test i <;> simp [h]

/-- For every `n ≥ 2` and positive `H = k / (n*k + slack)`, a single prepared
unsealed key works for every completion. Each individual escape has probability
`H`, as does acceptance for a key bound to one distinct tag. Acceptance with
the shared key has probability exactly `n*H > H`. -/
#tooth one_certificate_linear_loss :
    ∀ (n k slack : Nat) (hn : 2 ≤ n) (hk : 0 < k) (b : Boundary),
    let hd := Nat.lt_of_lt_of_le (Nat.mul_pos (show 0 < n by omega) hk)
      (Nat.le_add_right (n * k) slack)
    let d := completions n k slack hd
    let H : QProb := ⟨k, n * k + slack, hd⟩
    let prepared : Boundary × Option (Fin n) := (b, none)
    (∀ i, matchesKey false prepared b i = true) ∧
    (∀ i : Fin n, accepted d (fun j => decide (i = j)) = H) ∧
    (∀ i : Fin n, accepted d (matchesKey true (b, some i) b) = H) ∧
    accepted d (matchesKey false prepared b) = scaleNat n H ∧
    lt H (accepted d (matchesKey false prepared b)) := by
  intro n k slack hn hk b hd d H prepared
  have single (i : Fin n) : accepted d (fun j => decide (i = j)) = H := by
    unfold d
    rw [accepted_eq]
    simp only [decide_eq_true_eq, ← listSumNat_finRange,
      listSumNat_map_single _ (nodup_finRange n) i (mem_finRange i) k]
    rfl
  have total : accepted d (matchesKey false prepared b) = scaleNat n H := by
    unfold d
    rw [accepted_eq]
    simp [prepared, matchesKey, scaleNat, H]
  refine ⟨fun _ => by simp [prepared, matchesKey], single, ?_, total, ?_⟩
  · intro i
    have eq : matchesKey true (b, some i) b = (fun j => decide (i = j)) := by
      funext j
      simp [matchesKey]
    rw [eq, single]
  · rw [total]
    have hlt : k < n * k := by
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < n by omega) hk
    exact Nat.mul_lt_mul_of_pos_right hlt hd

end Dsig.Prelude.FlatContinuations.Unsealed

#assert_std_axioms Dsig.Prelude.FlatContinuations.Unsealed.one_certificate_linear_loss
