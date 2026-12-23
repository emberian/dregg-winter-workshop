-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Emit.KeccakStateBits
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.LastProof.KeccakRow` — a round of `Keccak-p[1600]` on bits, in the pieces the last proof's table holds

The binary proofs before the last one hash with `Keccak-p[1600, 12]`. The last proof's table holds, for each round, the parities of the
five columns of the round's input, the theta offsets, and the state after theta; the next round's input is chi of that state, which
is a polynomial of three of its cells and is not stored. On bits, with `f` the round's input (`Dsig.Emit.MlDsa`):

    parB f x z     the parity of column x                    the five bits of the column sum to it modulo two   (`odd_colSum`)
    dB f x z       the offset                                parB of column x - 1, xor parB of column x + 1 one place back
    thB f l z      the state after theta                     f xor dB
    roundB f rc    the round's output                        chi of three bits of thB, the constant in lane 0   (`roundB_chi`)

* `odd_colSum`, `colSum_le`: the five bits of a column sum to at most five, and to the column's parity modulo two.
* `roundB_chi`: bit `z` of lane `l` of a round's output is `chiB` of the bits `eB` of lanes `l`, `chi1 l`, `chi2 l`, xor the
  constant's bit in lane 0.
* `stAfter`, `stAfter_twelve`: twelve rounds with the constants `rc12` are `keccakP12Bits`.
-/

namespace Dsig.LastProof

set_option autoImplicit false

open Dsig.Emit
open Dsig.Emit.MlDsa (kn piSrc rhoSrc parB dB thB eB roundB)

/-- A digit read modulo two. -/
def odd (d : Nat) : Bool := d % 2 == 1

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

/-! ## A column -/

/-- The five bits of column `x` at place `z`, summed. -/
def colSum (f : Nat → Bool) (x z : Nat) : Nat := ((List.range 5).map fun y => (f (kn (x + 5 * y) z)).toNat).sum

theorem colSum_eq (f : Nat → Bool) (x z : Nat) : colSum f x z =
    (f (kn x z)).toNat + ((f (kn (x + 5) z)).toNat + ((f (kn (x + 10) z)).toNat + ((f (kn (x + 15) z)).toNat +
      ((f (kn (x + 20) z)).toNat + 0)))) := rfl

theorem colSum_le (f : Nat → Bool) (x z : Nat) : colSum f x z ≤ 5 := by
  rw [colSum_eq]
  have h0 := Bool.toNat_le (f (kn x z))
  have h1 := Bool.toNat_le (f (kn (x + 5) z))
  have h2 := Bool.toNat_le (f (kn (x + 10) z))
  have h3 := Bool.toNat_le (f (kn (x + 15) z))
  have h4 := Bool.toNat_le (f (kn (x + 20) z))
  omega

/-- The five bits of a column sum to its parity modulo two. -/
theorem odd_colSum (f : Nat → Bool) (x z : Nat) : odd (colSum f x z) = parB f x z := by
  rw [colSum_eq]
  unfold parB
  generalize f (kn x z) = a
  generalize f (kn (x + 5) z) = b
  generalize f (kn (x + 10) z) = c
  generalize f (kn (x + 15) z) = d
  generalize f (kn (x + 20) z) = e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-! ## Chi -/

/-- The lane one column on in the plane of lane `l`. -/
def chi1 (l : Nat) : Nat := (l + 1) % 5 + 5 * (l / 5)

/-- The lane two columns on in the plane of lane `l`. -/
def chi2 (l : Nat) : Nat := (l + 2) % 5 + 5 * (l / 5)

/-- Chi of a bit with the two after it in its plane. -/
def chiB (b0 b1 b2 : Bool) : Bool := b0 ^^ (!b1 && b2)

/-- **A round's output**: chi of three bits of the state after theta, rho and pi, and the constant's bit in lane 0. -/
theorem roundB_chi (f : Nat → Bool) (rc : UInt64) (l z : Nat) (hz : z < 64) :
    roundB f rc (64 * l + z) = (chiB (eB f l z) (eB f (chi1 l) z) (eB f (chi2 l) z) ^^ (decide (l = 0) && rc.toNat.testBit z)) := by
  unfold roundB chiB chi1 chi2
  simp only [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]
  by_cases h0 : l = 0
  · simp only [h0, ite_true, decide_true, Bool.true_and]
  · simp only [h0, ite_false, decide_false, Bool.false_and, Bool.xor_false]

/-! ## Twelve rounds -/

/-- The state after `j` rounds of `Keccak-p[1600, 12]`, on bits. -/
def stAfter (f : Nat → Bool) : Nat → Nat → Bool
  | 0 => f
  | j + 1 => roundB (stAfter f j) (rc12.getD j 0)

theorem stAfter_twelve (f : Nat → Bool) : stAfter f 12 = keccakP12Bits f := rfl

#assert_std_axioms odd_colSum colSum_le roundB_chi stAfter_twelve

end Dsig.LastProof
