-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Emit.KeccakStateBits
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.LastProof.KeccakRow` — a round of `Keccak-p[1600]` as identities over the integers, on digits read modulo two

The binary proofs before the last one hash with `Keccak-p[1600, 12]`. The last proof's table holds small digits, read modulo two
(`Dsig.LastProof.K192Row` does a product of the binary field that way). A round is two families of identities over the integers. With `A` the
1,600 digits of the state before, `D` the 320 digits of the theta offsets, `O` those of the state after, and carries `hD`, `h`:

    Σ of the ten digits of columns x - 1 and x + 1 (the second one bit back) = D[x][z] + 2 hD[x][z]                 (theta)
    B_i + B_(i+2) + B_(i+1) B_(i+2) + rc = O[n] + 2 h[n],   B = A + D at the place rho and pi bring to lane i          (chi)

`B` is not a cell: it is a sum of two. Read modulo two the first says `D` is the offset and the second that `O` is the round's output, since
`b_i xor (not b_(i+1) and b_(i+2))` is `b_i + b_(i+2) + b_(i+1) b_(i+2)` modulo two.

* `round_of_identities`: the two families give `roundB` (`Dsig.Emit.MlDsa`) on the digits read modulo two.
* `perm_of_identities`: twelve rounds with the constants `rc12` give `keccakP12Bits`.
* `thetaSum_le`, `chiSum_le`: on bits the sums are at most `10` and `9`, so an honest carry of the first is at most `5` and of the second at
  most `4`, one digit below five.
-/

namespace Dsig.LastProof

set_option autoImplicit false

open Dsig.Emit
open Dsig.Emit.MlDsa (kn piSrc rhoSrc parB dB thB eB roundB)

/-- A digit read modulo two. -/
def odd (d : Nat) : Bool := d % 2 == 1

/-- The ten digits whose parity is the theta offset of column `x` at bit `z`: columns `x - 1`, and `x + 1` one bit back. -/
def thetaSum (A : Nat → Nat) (x z : Nat) : Nat :=
  ((List.range 5).map fun y => A (kn ((x + 4) % 5 + 5 * y) z) + A (kn ((x + 1) % 5 + 5 * y) ((z + 63) % 64))).sum

/-- Bit `z` of lane `l` after theta, as the sum of two digits. -/
def thD (A D : Nat → Nat) (l z : Nat) : Nat := A (kn l z) + D (64 * (l % 5) + z)

/-- Bit `z` of lane `i` after theta, rho and pi, as the sum of two digits. -/
def eD (A D : Nat → Nat) (i z : Nat) : Nat := thD A D (piSrc i) (rhoSrc (piSrc i) z)

/-- The left side of (chi) for the output's bit `n`. -/
def chiSum (A D : Nat → Nat) (rc : UInt64) (n : Nat) : Nat :=
  eD A D (n / 64) (n % 64) + eD A D ((n / 64 + 2) % 5 + 5 * (n / 64 / 5)) (n % 64) +
    eD A D ((n / 64 + 1) % 5 + 5 * (n / 64 / 5)) (n % 64) * eD A D ((n / 64 + 2) % 5 + 5 * (n / 64 / 5)) (n % 64) +
    (if n / 64 = 0 then (rc.toNat.testBit (n % 64)).toNat else 0)

/-- The identities of one round. -/
structure RoundIds (A D hD O h : Nat → Nat) (rc : UInt64) : Prop where
  theta : ∀ x z, x < 5 → z < 64 → thetaSum A x z = D (64 * x + z) + 2 * hD (64 * x + z)
  chi : ∀ n, n < 1600 → chiSum A D rc n = O n + 2 * h n

theorem odd_add (a b : Nat) : odd (a + b) = (odd a ^^ odd b) := by
  unfold odd
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

theorem odd_mul (a b : Nat) : odd (a * b) = (odd a && odd b) := by
  unfold odd
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [Nat.mul_mod, ha, hb]

theorem odd_add_two_mul (a k : Nat) : odd (a + 2 * k) = odd a := by
  unfold odd
  rw [Nat.add_mul_mod_self_left]

theorem odd_toNat (b : Bool) : odd b.toNat = b := by cases b <;> rfl

/-- The sum of (theta) written out. -/
theorem thetaSum_eq (A : Nat → Nat) (x z : Nat) : thetaSum A x z =
    (A (kn ((x + 4) % 5) z) + A (kn ((x + 1) % 5) ((z + 63) % 64))) +
    ((A (kn ((x + 4) % 5 + 5) z) + A (kn ((x + 1) % 5 + 5) ((z + 63) % 64))) +
    ((A (kn ((x + 4) % 5 + 10) z) + A (kn ((x + 1) % 5 + 10) ((z + 63) % 64))) +
    ((A (kn ((x + 4) % 5 + 15) z) + A (kn ((x + 1) % 5 + 15) ((z + 63) % 64))) +
    (A (kn ((x + 4) % 5 + 20) z) + A (kn ((x + 1) % 5 + 20) ((z + 63) % 64)))))) := rfl

theorem xor_pairs (a b c d e a' b' c' d' e' : Bool) :
    ((a ^^ a') ^^ ((b ^^ b') ^^ ((c ^^ c') ^^ ((d ^^ d') ^^ (e ^^ e'))))) =
      ((a ^^ b ^^ c ^^ d ^^ e) ^^ (a' ^^ b' ^^ c' ^^ d' ^^ e')) := by
  simp only [Bool.xor_comm, Bool.xor_left_comm]

/-- The parity of the ten digits is the theta offset. -/
theorem odd_thetaSum (A : Nat → Nat) (x z : Nat) : odd (thetaSum A x z) = dB (fun m => odd (A m)) x z := by
  rw [thetaSum_eq]
  simp only [odd_add, dB, parB]
  exact xor_pairs _ _ _ _ _ _ _ _ _ _

theorem odd_thD {A D hD O h : Nat → Nat} {rc : UInt64} (hid : RoundIds A D hD O h rc) (l z : Nat) (hz : z < 64) :
    odd (thD A D l z) = thB (fun m => odd (A m)) l z := by
  have ht := congrArg odd (hid.theta (l % 5) z (Nat.mod_lt _ (by decide)) hz)
  rw [odd_thetaSum, odd_add_two_mul] at ht
  unfold thD thB
  rw [odd_add, ht]

theorem odd_eD {A D hD O h : Nat → Nat} {rc : UInt64} (hid : RoundIds A D hD O h rc) (i z : Nat) :
    odd (eD A D i z) = eB (fun m => odd (A m)) i z :=
  odd_thD hid _ _ (Nat.mod_lt _ (by decide))

/-- `chi` in the ring of two elements. -/
theorem chi_bool (a b c : Bool) : (a ^^ c ^^ (b && c)) = (a ^^ (!b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem eD_le {A D : Nat → Nat} (hA : ∀ m, A m ≤ 1) (hD : ∀ m, D m ≤ 1) (i z : Nat) : eD A D i z ≤ 2 :=
  Nat.add_le_add (hA _) (hD _)

/-- **A round.** Where the identities hold, the digits after, read modulo two, are the round of the digits before. -/
theorem round_of_identities (A D hD O h : Nat → Nat) (rc : UInt64) (hid : RoundIds A D hD O h rc) :
    ∀ n, n < 1600 → odd (O n) = roundB (fun m => odd (A m)) rc n := by
  intro n hn
  have hc := congrArg odd (hid.chi n hn)
  rw [odd_add_two_mul] at hc
  rw [← hc]
  unfold chiSum roundB
  simp only [odd_add, odd_mul, odd_eD hid, chi_bool]
  by_cases h0 : n / 64 = 0
  · simp only [h0, ite_true, odd_toNat]
  · simp only [h0, ite_false]
    exact Bool.xor_false _

/-- **Twelve rounds.** States `S 0 .. S 12`, each round with its offsets and carries and the constant `rc12[j]`: the last state is
`Keccak-p[1600, 12]` of the first. -/
theorem perm_of_identities (S D hD h : Nat → Nat → Nat)
    (hid : ∀ j, j < 12 → RoundIds (S j) (D j) (hD j) (S (j + 1)) (h j) (rc12.getD j 0)) :
    ∀ n, n < 1600 → odd (S 12 n) = keccakP12Bits (fun m => odd (S 0 m)) n := by
  have key : ∀ k, k ≤ 12 → ∀ n, n < 1600 →
      odd (S k n) = (rc12.take k).foldl (fun acc rc => roundB acc rc) (fun m => odd (S 0 m)) n := by
    intro k
    induction k with
    | zero => intro _ n _; rfl
    | succ k ih =>
      intro hk n hn
      have hlen : k < rc12.length := by
        have : rc12.length = 12 := rfl
        omega
      rw [round_of_identities _ _ _ _ _ _ (hid k (by omega)) n hn, List.take_succ_eq_append_getElem hlen,
        List.foldl_append, show rc12.getD k 0 = rc12[k] by simp [List.getD, hlen]]
      exact roundB_congr (ih (by omega)) _ n hn
  exact key 12 (Nat.le_refl _)

/-- On bits the ten digits of (theta) sum to at most ten. -/
theorem thetaSum_le (A : Nat → Nat) (hA : ∀ m, A m ≤ 1) (x z : Nat) : thetaSum A x z ≤ 10 := by
  rw [thetaSum_eq]
  exact Nat.add_le_add (Nat.add_le_add (hA _) (hA _)) (Nat.add_le_add (Nat.add_le_add (hA _) (hA _))
    (Nat.add_le_add (Nat.add_le_add (hA _) (hA _)) (Nat.add_le_add (Nat.add_le_add (hA _) (hA _))
      (Nat.add_le_add (hA _) (hA _)))))

/-- On bits the left side of (chi) is at most nine: its carry is one digit below five. -/
theorem chiSum_le (A D : Nat → Nat) (hA : ∀ m, A m ≤ 1) (hD : ∀ m, D m ≤ 1) (rc : UInt64) (n : Nat) : chiSum A D rc n ≤ 9 := by
  unfold chiSum
  have hr : (if n / 64 = 0 then (rc.toNat.testBit (n % 64)).toNat else 0) ≤ 1 := by
    split
    · exact Bool.toNat_le _
    · exact Nat.zero_le _
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eD_le hA hD _ _) (eD_le hA hD _ _))
    (Nat.mul_le_mul (eD_le hA hD _ _) (eD_le hA hD _ _))) hr

#assert_std_axioms round_of_identities perm_of_identities thetaSum_le chiSum_le

end Dsig.LastProof
