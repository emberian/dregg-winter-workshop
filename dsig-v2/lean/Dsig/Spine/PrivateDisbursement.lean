import Std

/-!
A single-owner pot between two credits. Releases include fees. A surviving note
or a change of authority must terminate the interval. All arithmetic here is exact.
-/
namespace Dsig.Spine.PrivateDisbursement

/-- Every hidden remainder is solvent and fits the same cap as the funded pot. -/
theorem remainder (funded change cap : Nat) (paid pending : List Nat)
    (balance : funded = (paid ++ pending).sum + change) (limit : funded ≤ cap) :
    paid.sum ≤ funded ∧ funded - paid.sum = pending.sum + change ∧
    funded - paid.sum ≤ cap := by
  rw [List.sum_append] at balance
  omega

/-- Execution semantics for a private sequence of disbursements.
Subtraction is enabled only if the debit fits the current balance. -/
def pays : Nat → List Nat → Nat → Prop
  | b, [], z => b = z
  | b, x :: xs, z => x ≤ b ∧ pays (b - x) xs z

/-- Checking the endpoint is both necessary and sufficient for safe execution. -/
theorem pays_iff (funded change : Nat) (releases : List Nat) :
    pays funded releases change ↔ funded = releases.sum + change := by
  induction releases generalizing funded with
  | nil => simp [pays]
  | cons x xs ih =>
    rw [pays, ih, List.sum_cons]
    omega

/-- Conversely, the two sides of a credit must be checked independently.
A future credit of 4 makes the final equation true but cannot fund the first 9. -/
example : 5 + 4 = [9].sum + 0 ∧ ¬ pays 5 [9] 0 := by simp [pays]

/-- Even a nonnegative endpoint cannot justify a wrapping accumulator. -/
example : 2 % 16 = ([10, 8].sum + 0) % 16 ∧ ¬ pays 2 [10, 8] 0 := by simp [pays]

end Dsig.Spine.PrivateDisbursement
