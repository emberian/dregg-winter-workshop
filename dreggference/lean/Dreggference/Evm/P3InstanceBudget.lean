-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3SoundnessBudget
import Dreggference.Evm.P3S03Program
import Dreggference.Evm.P3ExitProgram

/-!
# The soundness budget of the two programs that run

`P3SoundnessBudget` prices a whole argument against the accounting
envelopes and leaves its two burdens, a per-prefix cover (`Covered`) and the
Fiat–Shamir reductions (`Reductions`), as hypotheses. This file states what
is proved today about the two concrete programs, `P3S03Program.system` and
`P3ExitProgram.system`, in the same units.

* `s03_bits`, `exit_bits`: over a challenge set of `2^bits` field elements,
  a table that does not satisfy the gates is accepted with an authenticated
  opening on at most a `2^-(bits - 8)` fraction of the 69 S03 challenges
  (`2^-(bits - 7)` of the 63 ExitP challenges), plus the fraction on which
  the opening itself is false. At the deployed field of `2^192` elements
  that is `2^-184` and `2^-185`. These are the interactive bounds of
  `P3S03Program.sound` and `P3ExitProgram.sound` (137 and 125 over the field
  size), for the whole experiment.
* The two `example`s compare the degree ledger of `P3SoundnessBudget`
  (`Relation.degree`, summed over `Relation.outer` draws: 138 and 126) with
  the numerators those theorems prove (137 and 125): the ledger's per-draw
  caps cover the proved totals.

What the budget still asks and nothing proves: a bound at every prefix of
the transcript (the state function behind `Covered`; `s03_bits` counts
complete challenge tuples), the opening's own error, and the reductions from
the hashed transcript to the interactive experiment. `Layout` in both
theorems is evaluated on every build by the graphs' `fits`.
-/
namespace Dreggference.Evm.P3InstanceBudget
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3SoundnessBudget

/-- A count `a N ≤ c N^(d+1) + f N` over `N = 2^bits` challenges with
`c ≤ 2^k` leaves `a` at most a `2^-(bits - k)` fraction of the `N^(d+1)`
tuples, beside `f`. -/
theorem bits_of_count {a f c d bits k : Nat} (hc : c ≤ 2 ^ k) (hk : k ≤ bits)
    (h : a * 2 ^ bits ≤ c * (2 ^ bits) ^ (d + 1) + f * 2 ^ bits) :
    a * 2 ^ (bits - k) ≤ (2 ^ bits) ^ (d + 1) + f * 2 ^ (bits - k) := by
  have pos : 0 < 2 ^ bits := Nat.pow_pos (by decide)
  have h1 : a ≤ c * (2 ^ bits) ^ d + f := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc a * 2 ^ bits ≤ c * (2 ^ bits) ^ (d + 1) + f * 2 ^ bits := h
      _ = (c * (2 ^ bits) ^ d + f) * 2 ^ bits := by rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc]
  have hK : 2 ^ k * 2 ^ (bits - k) = 2 ^ bits := by rw [← Nat.pow_add, Nat.add_sub_cancel' hk]
  calc a * 2 ^ (bits - k) ≤ (c * (2 ^ bits) ^ d + f) * 2 ^ (bits - k) := Nat.mul_le_mul_right _ h1
    _ = c * 2 ^ (bits - k) * (2 ^ bits) ^ d + f * 2 ^ (bits - k) := by
        rw [Nat.add_mul, Nat.mul_right_comm]
    _ ≤ 2 ^ bits * (2 ^ bits) ^ d + f * 2 ^ (bits - k) := by
        apply Nat.add_le_add_right
        apply Nat.mul_le_mul_right
        rw [← hK]
        exact Nat.mul_le_mul_right _ hc
    _ = (2 ^ bits) ^ (d + 1) + f * 2 ^ (bits - k) := by rw [Nat.pow_succ, Nat.mul_comm]

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **S03 at a field of `2^bits` elements.** The hypotheses are those of
`P3S03Program.sound`: `lay` is evaluated by `P3S03Graph.fits`, `hz` is a
property of the binary commitment, and the opening's error is the last
term. -/
theorem s03_bits (two : ∀ x : R, add x x = zero) {S : List R} (hS : S.Nodup) {bits : Nat}
    (size : S.length = 2 ^ bits) (hb : 8 ≤ bits) (basis : Nat → R) {pub : List (BitVec 64)}
    (hp : pub.length = 44) (lay : P3S03Program.Layout) (w : Nat → BitVec 64) (z : Nat → R)
    (hz : logical z = P3S03Program.bits w) (A : Strategy R) (O : Opening R)
    (bad : ¬ P3S03Graph.Sat pub w) :
    ((tuples S 69).filter (authenticated (P3S03Program.system basis pub).program A O)).length *
        2 ^ (bits - 8) ≤
      (2 ^ bits) ^ 69 + ((tuples S 69).filter (falseOpening z O)).length * 2 ^ (bits - 8) := by
  have h := P3S03Program.sound two hS basis hp lay w z hz A O bad
  rw [size] at h
  exact bits_of_count (c := 137) (d := 68) (k := 8) (by decide) hb h

/-- **ExitP at a field of `2^bits` elements.** The hypotheses are those of
`P3ExitProgram.sound`. -/
theorem exit_bits (two : ∀ x : R, add x x = zero) {S : List R} (hS : S.Nodup) {bits : Nat}
    (size : S.length = 2 ^ bits) (hb : 7 ≤ bits) (basis : Nat → R) {pub : List (BitVec 64)}
    (hp : pub.length = 44) (lay : P3ExitProgram.Layout) (w : Nat → BitVec 64) (z : Nat → R)
    (hz : logical z = P3S03Program.bits w) (A : Strategy R) (O : Opening R)
    (bad : ¬ P3ExitGraph.Sat pub w) :
    ((tuples S 63).filter (authenticated (P3ExitProgram.system basis pub).program A O 20)).length *
        2 ^ (bits - 7) ≤
      (2 ^ bits) ^ 63 + ((tuples S 63).filter (falseOpening z O 20)).length * 2 ^ (bits - 7) := by
  have h := P3ExitProgram.sound two hS basis hp lay w z hz A O bad
  rw [size] at h
  exact bits_of_count (c := 125) (d := 62) (k := 7) (by decide) hb h

/-- The degree ledger over the outer draws, against the proved numerators
137 and 125. -/
example : ((List.range Relation.s03.outer).map Relation.s03.degree).sum = 138 := by decide
example : ((List.range Relation.exitP.outer).map Relation.exitP.degree).sum = 126 := by decide

#assert_std_axioms s03_bits
#assert_std_axioms exit_bits

end Dreggference.Evm.P3InstanceBudget
