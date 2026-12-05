import Hfhss.ConcreteSecurity.Shipped.Planes6

/-!
# Controls for the checkers themselves (`ConcreteSecurity/CheckerControls.lean`)

Each soundness theorem of this directory has the form "if the checker accepts, the bound holds". A
checker that accepted everything would make those theorems worthless without making them false, so
each checker gets an input it must reject.

* `rejects_log2_one_ulp`, `rejects_log2_consistent`: the `log2` enclosures are one unit of `2^-40` wide and
  agree with `log2 9 = 2 log2 3`, `log2 6 = 1 + log2 3`.
* `rejects_weigh_needs_distinct`: the weighing bound fails for a list that repeats a candidate, so the
  distinctness hypothesis of `guess_weigh` is used.
* `rejects_hybrid_rejects_above`: the certificate of the deployed row, accepted at `148.3` bits, is
  rejected at `148.4`.
* `rejects_hybrid_needs_tail`: the same certificate without its last block (the one that covers every
  larger number of guessed coordinates) is rejected.
* `rejects_hybrid_needs_every_block`: without one middle block, the pairwise adjacency of blocks rejects it.
* `rejects_primal_rejects_at_bound`: the primal test does not exclude the block size the row attains.

The parameter-level controls (a smaller dimension admits an explicit attack) are in `Shipped/Controls.lean`,
and the dual check is shown to fail one notch above its threshold in every `Shipped` row file.
-/

namespace Hfhss.ConcreteSecurity

open Shipped

theorem rejects_log2_one_ulp :
    log2Hi 3 = log2Lo 3 + 1 ∧ log2Hi 175107974924611 = log2Lo 175107974924611 + 1 := by decide +kernel

theorem rejects_log2_consistent :
    log2Lo 9 ≤ 2 * log2Hi 3 ∧ 2 * log2Lo 3 ≤ log2Hi 9 ∧
      log2Lo 6 ≤ scale + log2Hi 3 ∧ scale + log2Lo 3 ≤ log2Hi 6 := by decide +kernel

/-- Five copies of one candidate of weight `3`, `Λ = 2`: `30 ≤ 29` is false. -/
theorem rejects_weigh_needs_distinct :
    ¬ (Guess.lsum (Guess.wt [3]) (List.replicate 5 [0]) * 2
        ≤ (List.replicate 5 [0]).length * (2 * 2) + (Guess.sq [3]).sum ^ 1) := by decide

/-- The hybrid checker of `hybrid_cost_ge` rejects the deployed certificate one notch above its
    threshold. Only the rejecting piece is evaluated: the third chunk fails (as do the next three),
    which makes `hybridOK` false by `hybridOK_false_of_chunk`. At the accepted threshold `148.3` every
    chunk passes (`planes6.classical.hyb0` .. `hyb11`). -/
theorem rejects_hybrid_rejects_above :
    hybridOK planes6.params spikeClassical 0 1484 10 planes6.weights 509 2359 460
      planes6.classical.blocks = false :=
  hybridOK_false_of_chunk
    (a := planes6.classical.blocks0 ++ planes6.classical.blocks1) (c := planes6.classical.blocks2)
    (b := planes6.classical.blocks3 ++ (planes6.classical.blocks4 ++ (planes6.classical.blocks5 ++
      (planes6.classical.blocks6 ++ (planes6.classical.blocks7 ++ (planes6.classical.blocks8 ++
      (planes6.classical.blocks9 ++ (planes6.classical.blocks10 ++ planes6.classical.blocks11))))))))
    (by simp only [planes6.classical.blocks, List.append_assoc]) (by decide +kernel)

/-- Without its last block (the one with `nrmin = 0`, covering every larger guess count) the same
    certificate fails the adjacency condition, so `hybridOK` rejects it at the accepted threshold. -/
theorem rejects_hybrid_needs_tail :
    hybridOK planes6.params spikeClassical 0 1483 10 planes6.weights 508 2359 460
      planes6.classical.blocks.dropLast = false :=
  hybridOK_false_of_adj (by decide +kernel)

/-- Without one middle block the guess counts it covered are covered by no block: the block before
    it now claims `nrmin` past the next block's start, so the pairwise adjacency condition rejects
    the list at the accepted threshold (the last block is still the `nrmin = 0` one). -/
theorem rejects_hybrid_needs_every_block :
    hybridOK planes6.params spikeClassical 0 1483 10 planes6.weights 508 2359 460
      (planes6.classical.blocks.eraseIdx 5) = false :=
  hybridOK_false_of_adj (by decide +kernel)

theorem rejects_primal_rejects_at_bound : primalExcluded planes6.params false 518 = false := by decide +kernel

/-! ## The hypotheses of the row statements are satisfiable -/

section Field

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- Guessing nothing: the empty vector is a candidate list of size `1` and mass `1`, so the hybrid
    clause of a `RowBound` is not vacuous for want of candidate lists (and at `g = 0` it bounds the
    dual attack on all `n` coordinates). -/
theorem guessList_empty (w : List Nat) : GuessList (K := K) w 0 1 1 := by
  refine ⟨[[]], by simp, ?_, rfl, OrderedRing.zero_lt_one, ?_⟩
  · intro v hv
    have : v = [] := by simpa using hv
    subst this
    exact ⟨rfl, fun i hi => by cases hi⟩
  · show (1 : K) * ((w.sum : Nat) : K) ^ 0 ≤ ((1 + 0 : Nat) : K)
    rw [Semiring.pow_zero]
    have : ((1 + 0 : Nat) : K) = 1 := by grind
    rw [this]; grind

end Field

end Hfhss.ConcreteSecurity
