import Dsig.Bls12381.Field

/-!
# `Dsig.Bls12381.Schedule` — the bits a left-to-right square-and-multiply visits

`lowBits k` is the list of the bits of `k` below its top bit, most significant first: the
schedule of every left-to-right double-and-add or square-and-multiply that starts from the base
(the top bit). `lowBits_two_le` peels the lowest bit off (`lowBits k = lowBits (k / 2) ++ [bit 0]`
for `k ≥ 2`), and `pow_lowBits` shows the square-and-multiply fold over it is `c ^ k` in any
commutative ring. The circuits' chains (the `|x|`-power of the residue check, the Miller loop,
the subgroup checks by `r`) follow this list.
-/

namespace Dsig.Bls12381

open Lean.Grind

set_option autoImplicit false

/-- The bits of `k` below its top bit, most significant first. -/
def lowBits (k : Nat) : List Bool := (List.range k.log2).reverse.map fun j => k.testBit j

@[simp] theorem lowBits_length (k : Nat) : (lowBits k).length = k.log2 := by simp [lowBits]

theorem log2_two_le {k : Nat} (hk : 2 ≤ k) : k.log2 = (k / 2).log2 + 1 := by
  rw [Nat.log2_def k]; simp [show ¬ k < 2 by omega]

/-- Peeling the lowest bit. -/
theorem lowBits_two_le {k : Nat} (hk : 2 ≤ k) : lowBits k = lowBits (k / 2) ++ [k.testBit 0] := by
  unfold lowBits
  rw [log2_two_le hk, List.range_succ_eq_map, List.reverse_cons, List.map_append]
  simp only [List.map_cons, List.map_nil, List.map_reverse, List.map_map]
  congr 2
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, Nat.testBit_succ]

/-- One square-and-multiply step. -/
def sqMul {α : Type} [CommRing α] (c : α) (d : α) (b : Bool) : α := if b then d * d * c else d * d

theorem pow_lowBits {α : Type} [CommRing α] (c : α) : ∀ k : Nat, 1 ≤ k →
    (lowBits k).foldl (sqMul c) c = c ^ k
  | k, hk => by
    by_cases h2 : 2 ≤ k
    · rw [lowBits_two_le h2, List.foldl_append, pow_lowBits c (k / 2) (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, sqMul]
      have hk2 := Nat.div_add_mod k 2
      rw [Nat.testBit_zero]
      split
      · next h =>
        have : k % 2 = 1 := by simpa using h
        conv => rhs; rw [← hk2, this, Semiring.pow_add, pow_mul', Semiring.pow_two, Semiring.pow_one,
          CommSemiring.mul_pow]
      · next h =>
        have : k % 2 = 0 := by simp at h; omega
        conv => rhs; rw [← hk2, this, Nat.add_zero, pow_mul', Semiring.pow_two, CommSemiring.mul_pow]
    · have : k = 1 := by omega
      subst this
      simp [lowBits, Semiring.pow_one]

#guard lowBits 0b1101 == [true, false, true]
#guard (lowBits xAbs).length == 63
#guard ((lowBits xAbs).filter id).length == 5

end Dsig.Bls12381
