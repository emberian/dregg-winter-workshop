-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.FlatCCountBatch

/-! # Splitting the flat transcript at the claim batch

Give the runs only the first N challenges. Fix the batch strategy on
that prefix before supplying the suffix. The resulting game inherits
the individual receiver counts and has the claim batch count on the
same table, without assuming a batch layout proof from the caller. -/

namespace Dsig.Verifier.FlatCSound

open Dsig.Piop Dsig.Piop.Twist CommRingOps
open Dsig.Verifier.FlatCModel
open Dsig.Verifier.ClaimBatchCSound (decode)
set_option autoImplicit false

variable {F : Type} [LawfulField F] (G : Game F) (N : Nat)
  (cw : UInt64 → UInt64) (P : List F → List F → Nat → List F)

/-- Keep the statement and the zero test fixed throughout the game. -/
def splitBatch : Game F where
  E c := { G.E (c.take N) with
    cbw := cw
    cbP := P (c.take N)
    cbch := c.drop N
    cbIsZ := (G.E []).cbIsZ
    cbIsZ_ok := (G.E []).cbIsZ_ok }
  hw c := (G.hw (c.take N)).trans (G.hw ([].take N)).symm

theorem splitBatch_zero : ((splitBatch G N cw P).E []).w = (G.E []).w := G.hw ([].take N)

theorem splitBatch_runs (c : List F) :
    runs ((splitBatch G N cw P).E c) = runs (G.E (c.take N)) := rfl

theorem splitBatch_laid :
    BatchLaid (splitBatch G N cw P) N cw (G.E []).cbIsZ (G.E []).cbIsZ_ok P where
  runs p x hp := by rw [splitBatch_runs, splitBatch_runs, List.take_left' hp, ← hp, List.take_length]
  words _ _ _ := rfl
  env p x pts hp _ := by
    simp only [splitBatch, FlatEnv.cbEnv, List.take_left' hp, List.drop_left' hp]

private theorem kinds_eq (A B : FlatEnv F) (hw : A.w = B.w) (o n k : UInt64) :
    FlatC.kindsOk (MTk A) o n k = FlatC.kindsOk (MTk B) o n k := by
  conv => lhs; rw [FlatC.kindsOk]
  conv => rhs; rw [FlatC.kindsOk]
  by_cases h : k < n
  · simp only [h, ↓reduceDIte, FlatC.rd, word_def, hw]
    rw [kinds_eq A B hw o n (k + 1)]
    rfl
  · simp only [h, ↓reduceDIte]
termination_by (n - k).toNat
decreasing_by exact FlatC.sub_succ_lt h

theorem splitBatch_ok (hok : FlatC.wordsOk (MTk (G.E [])) = true) (c : List F) :
    FlatC.wordsOk (MTk ((splitBatch G N cw P).E c)) = true := by
  have hw : ((splitBatch G N cw P).E c).w = (G.E []).w := G.hw _
  simp only [FlatC.wordsOk, kinds_eq _ _ hw, FlatC.rd, word_def, hw] at hok ⊢
  exact hok

variable [DecidableEq F]

theorem splitBatch_counted (h2 : Char2 F) (hok : FlatC.wordsOk (MTk (G.E [])) = true)
    (hend : (G.E []).w 0 = 1) (S : List F) (hS : S.Nodup) (W : List Bool → F)
    (K : Nat) (h64 : K < 2 ^ 64)
    (hK : ∀ p, p ∈ tuples S N → ((runs (G.E p)).flatMap (·.claims)).length ≤ K) :
    BatchCounted (splitBatch G N cw P) (tabOf (cw 1).toNat ((decode cw).logical W))
      (tabOf (cw 2).toNat W) S N (1 + (cw 2).toNat) (K - 1 + 2 * (cw 2).toNat) := by
  refine batch_counted h2 (splitBatch G N cw P) (splitBatch_ok G N cw P hok) (by rw [splitBatch_zero]; exact hend) (splitBatch_laid G N cw P)
    S hS W K h64 fun p hp => ?_
  rw [splitBatch_runs, List.take_of_length_le (Nat.le_of_eq (tuples_length S N p hp))]
  exact hK p hp

section receivers
variable {CF : Dsig.BinField.ChallengeField} [DecidableEq CF.E]
  {pins : Dsig.Compiler.ArxPinned.Pinned CF} {H : Game CF.E} {a n j : Nat}
  (r : Laid pins H a n j) (b : Nat) (w : UInt64 → UInt64)
  (strategy : List CF.E → List CF.E → Nat → List CF.E)

/-- Suffix challenges do not affect the count of any of the four kinds
of receiver, including a run before the last one. -/
theorem splitBatch_receiver (hj : j < H.nRuns) (t : Nat → Bool)
    (S : List CF.E) (hS : S.Nodup) (bad : ¬ r.Rel t) :
    RunCounted (splitBatch H (a + n + b) w strategy) (bitsTab t) S j a n r.err := by
  have hc := r.counted hj t S hS bad
  have cut (c : List CF.E) :
      runAccTrue (splitBatch H (a + n + b) w strategy) (bitsTab t) c j =
        runAccTrue H (bitsTab t) (c.take (a + n + b)) j := rfl
  have len (p x : List CF.E) (hp : p.length = a) (hx : x.length = n) :
      (p ++ x).length ≤ a + n + b := by simp [hp, hx]
  constructor
  · intro p x y hp hx
    rw [cut, cut, List.take_append, List.take_of_length_le (len p x hp hx)]
    exact hc.1 p x _ hp hx
  · intro p hp
    have he : ((tuples S n).filter fun x =>
        runAccTrue (splitBatch H (a + n + b) w strategy) (bitsTab t) (p ++ x) j) =
        ((tuples S n).filter fun x => runAccTrue H (bitsTab t) (p ++ x) j) := by
      refine List.filter_congr fun x hx => ?_
      rw [cut, List.take_of_length_le (len p x (tuples_length _ _ _ hp) (tuples_length _ _ _ hx))]
    rw [he]
    exact hc.2 p hp

theorem splitBatch_sound (hok : FlatC.wordsOk (MTk (H.E [])) = true)
    (hend : (H.E []).w 0 = 1) (hj : j < H.nRuns) (t : Nat → Bool)
    (S : List CF.E) (hS : S.Nodup) (bad : ¬ r.Rel t) (W : List Bool → CF.E)
    (logical : tabOf (w 1).toNat ((decode w).logical W) = bitsTab t)
    (K : Nat) (h64 : K < 2 ^ 64)
    (hK : ∀ p, p ∈ tuples S (a + n + b) → ((runs (H.E p)).flatMap (·.claims)).length ≤ K) :
    ((tuples S (a + n + b + (1 + (w 2).toNat))).filter
      (redAccTrue (splitBatch H (a + n + b) w strategy) (tabOf (w 2).toNat W))).length * S.length ≤
      (r.err + (K - 1 + 2 * (w 2).toNat)) * S.length ^ (a + n + b + (1 + (w 2).toNat)) := by
  have hc := splitBatch_counted H (a + n + b) w strategy CF.char2 hok hend S hS W K h64 hK
  rw [logical] at hc
  exact flat_batched_count (splitBatch H (a + n + b) w strategy)
    (splitBatch_ok H _ w strategy hok) (by rw [splitBatch_zero]; exact hend) _ _ S j a n b _ _ _
    (by unfold Game.nRuns; rw [splitBatch_zero]; exact hj)
    (splitBatch_receiver r b w strategy hj t S hS bad) hc
end receivers

#assert_std_axioms splitBatch_laid splitBatch_counted splitBatch_receiver splitBatch_sound

end Dsig.Verifier.FlatCSound
