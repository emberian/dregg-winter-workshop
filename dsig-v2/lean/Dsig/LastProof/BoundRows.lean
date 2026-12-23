-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.Hashed
import Dsig.Piop.SplitEqSvoSumcheck

/-!
# `Dsig.LastProof.BoundRows`: the hashing's check with its first rounds made from the digits

The hashing's check binds a row's top bit first. After `m` of the `m + n` row variables, a read of the table at row `r` of the `2^n` left
is a sum over the `2^m` rows `r + 2^n h`, `eq` of the challenges at `h` with its bits reversed (`bound_read`). A read of a row above is of
each of those rows' row above, a first row standing for those above it; so rows -1 and -2 of what is left are sums too, and the prover
(`dsig_lastproof::hashed::packed`) makes any row from the digits alone. `hash_rounds`: the rounds are those of the folded tables.
-/

namespace Dsig.LastProof

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.SplitEqSvo CommRingOps LawfulCommRing

/-- A reversal by parts: the low bits' is the high part. -/
theorem rev_add : ∀ (m n i y : Nat), i < 2 ^ m → rev (m + n) (i + 2 ^ m * y) = rev n y + 2 ^ n * rev m i
  | 0, n, i, y, h => by
    obtain rfl : i = 0 := by rw [Nat.pow_zero] at h; omega
    show rev (0 + n) (0 + 2 ^ 0 * y) = rev n y + 2 ^ n * 0
    rw [Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  | m + 1, n, i, y, h => by
    have h2 : i / 2 < 2 ^ m := by rw [Nat.pow_succ] at h; omega
    rw [show 2 ^ (m + 1) * y = 2 * (2 ^ m * y) by rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc], show m + 1 + n = m + n + 1 by omega]
    show 2 ^ (m + n) * ((i + 2 * (2 ^ m * y)) % 2) + rev (m + n) ((i + 2 * (2 ^ m * y)) / 2)
      = rev n y + 2 ^ n * (2 ^ m * (i % 2) + rev m (i / 2))
    rw [show (i + 2 * (2 ^ m * y)) % 2 = i % 2 by omega, show (i + 2 * (2 ^ m * y)) / 2 = i / 2 + 2 ^ m * y by omega,
      rev_add m n _ y h2, Nat.pow_add, Nat.mul_comm (2 ^ m) (2 ^ n), Nat.mul_assoc, Nat.mul_add]
    omega

theorem div_low (m n i y : Nat) (h : i < 2 ^ m) : (i + 2 ^ m * y) / 2 ^ (m + n) = y / 2 ^ n := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt h, Nat.zero_add]

theorem hRow_add (m n i y : Nat) (h : i < 2 ^ m) : hRow (m + n) (i + 2 ^ m * y) = hRow n y + 2 ^ n * rev m i := by
  unfold hRow
  rw [Nat.pow_add, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
    Nat.div_eq_of_lt h, Nat.zero_add, rev_add m n i _ h]

variable {E : Type} [LawfulIntegralDomain E]

/-- **A read of the bound table, from the table.** -/
theorem bound_read (n : Nat) (T : Nat → E) (j : Nat) (rs : List E) (y : Nat) :
    foldAll (hashReadTab (rs.length + n) T j) rs y =
      sumTo (fun i => mul (eqTab rs i) (T (cellAt (hRow n y + 2 ^ n * rev rs.length i - (hashRead j).up)
        ((hashRead j).word (hWord n y)) ((hashRead j).place (hWord n y) (hPlace n y))))) (2 ^ rs.length) := by
  rw [bound_eq_sum]
  refine sumTo_congr _ fun i hi => ?_
  unfold hashReadTab
  rw [app_hCell, hRow_add _ n i y hi]
  unfold hWord hPlace
  rw [div_low _ n i y hi]

/-- **The hashing's rounds made from the table are those of the folded tables**, and so are all that come after. -/
theorem hash_rounds (k : Nat) (T : Nat → E) (τ : List E) (lam : E) (xs ys : List E) (m : Nat) :
    roundPoly (foldTermsAll (boundTerms xs (hashTerms k T τ lam)) ys) m = roundPoly (foldTermsAll (hashTerms k T τ lam) (xs ++ ys)) m := by
  rw [rounds_after]

#assert_std_axioms rev_add hRow_add bound_read hash_rounds

end Dsig.LastProof
