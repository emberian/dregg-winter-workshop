import Hfhss.DarkPouw

/-!
# The weight randomizer: `W S` is distributed like `S` (`WeightRandomizer.lean`)

Models `crates/dark-pouw/src/weight_binding.rs`. A job on a registered weight mines `W~ = W S`, each column tile of `W`
multiplied on the right by `S_j`, a pseudorandom element of `GL_r(GF(p))` hashed from the registered root
(`randomizer_block`). A structured block (a permutation, a diagonal) makes `X W` a gather; the randomizer is meant to
take that away from every miner.

1. `randomizer_left_mul_bijection`: for invertible `W` (`W W' = W' W = 1`), `S ↦ W S` is a bijection of `r × r`
   matrices with inverse `T ↦ W' T`.
2. `randomizer_preserves_units`: it maps invertible matrices onto invertible matrices, so it restricts to a bijection
   of `GL_r`. With `S` uniform on `GL_r`, `W S` is uniform on `GL_r` for every invertible `W`: its distribution does
   not depend on `W`'s structure.
3. `randomized_permutation_block_is_gatherable_no_more_often_than_random` (over `GF(3)`, `r = 2`, by enumeration of all
   `81` matrices): with `W` the swap permutation, `W S` is a permutation matrix for exactly as many `S` as `S` itself
   is (`2`), and the same holds restricted to invertible `S` (`2` of `48`). Without the randomizer, `W` itself is a
   permutation (gatherable) with probability `1` (`tooth_unrandomized_permutation_is_gatherable`).
4. `tooth_zero_block_not_rescued`: a zero block stays zero, `0 S = 0`, so the randomizer does not replace the rank
   check on the opened block.

This is a statement about the distribution of the mined block, not a circuit lower bound: a miner of a structured
invertible `W` faces exactly the same block distribution as a miner of a uniformly random invertible block. The step
from `TurboSHAKE256` output to uniform `S` is not mechanized.
-/

namespace Hfhss.DarkPouw.WeightRandomizer

open Lean.Grind

universe u
variable {R : Type u}

theorem mat_one_mul [Semiring R] {m n : Nat} (A : Mat R m n) : matOne (R := R) m * A = A := by
  apply mat_ext; intro i j
  show ringSum m (fun t => (if i = t then 1 else 0) * A t j) = A i j
  rw [ringSum_single m _ i (fun t ht => by
    rw [ite_eq_right (fun h => ht h.symm)]; exact Semiring.zero_mul _)]
  rw [ite_eq_left rfl]; exact Semiring.one_mul _

/-- `W` has the two-sided inverse `W'`. -/
def IsInverse [Semiring R] {r : Nat} (W W' : Mat R r r) : Prop := W * W' = matOne r ∧ W' * W = matOne r

/-- **Bijection**: for invertible `W`, `S ↦ W S` has the two-sided inverse `T ↦ W' T`. -/
theorem randomizer_left_mul_bijection [Semiring R] {r : Nat} (W W' : Mat R r r) (h : IsInverse W W') :
    Function.LeftInverse (fun T : Mat R r r => W' * T) (fun S => W * S) ∧
    Function.RightInverse (fun T : Mat R r r => W' * T) (fun S => W * S) := by
  refine ⟨fun S => ?_, fun T => ?_⟩
  · show W' * (W * S) = S
    rw [← mat_mul_assoc, h.2, mat_one_mul]
  · show W * (W' * T) = T
    rw [← mat_mul_assoc, h.1, mat_one_mul]

/-- **Units to units**: `S` is invertible iff `W S` is, for invertible `W`. -/
theorem randomizer_preserves_units [Semiring R] {r : Nat} (W W' : Mat R r r) (h : IsInverse W W') (S : Mat R r r) :
    (∃ S', IsInverse S S') ↔ (∃ T', IsInverse (W * S) T') := by
  constructor
  · rintro ⟨S', hs⟩
    refine ⟨S' * W', ?_, ?_⟩
    · rw [mat_mul_assoc, ← mat_mul_assoc S S' W', hs.1, mat_one_mul, h.1]
    · rw [mat_mul_assoc, ← mat_mul_assoc W' W S, h.2, mat_one_mul, hs.2]
  · rintro ⟨T', ht⟩
    refine ⟨T' * W, ?_, ?_⟩
    · have : S = W' * (W * S) := by rw [← mat_mul_assoc, h.2, mat_one_mul]
      rw [this, mat_mul_assoc, ← mat_mul_assoc (W * S) T' W, ht.1, mat_one_mul, h.2]
    · rw [mat_mul_assoc, ht.2]

/-! ## A concrete instance over `GF(3)`, `r = 2`, by enumeration -/

abbrev M2 := Mat (Fin 3) 2 2

instance : NeZero (3 : Nat) := ⟨by decide⟩

def mk (a b c d : Fin 3) : M2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => a | 0, _ => b | _, 0 => c | _, _ => d

def ent (M : M2) (i j : Nat) (hi : i < 2) (hj : j < 2) : Fin 3 := M ⟨i, hi⟩ ⟨j, hj⟩

/-- All `81` matrices. -/
def allM2 : List M2 :=
  (List.finRange 3).flatMap fun a => (List.finRange 3).flatMap fun b =>
    (List.finRange 3).flatMap fun c => (List.finRange 3).map fun d => mk a b c d

/-- `M` is a permutation matrix: `I` or the swap. -/
def isPerm (M : M2) : Bool :=
  (ent M 0 0 (by decide) (by decide) == 1 && ent M 0 1 (by decide) (by decide) == 0 &&
    ent M 1 0 (by decide) (by decide) == 0 && ent M 1 1 (by decide) (by decide) == 1) ||
  (ent M 0 0 (by decide) (by decide) == 0 && ent M 0 1 (by decide) (by decide) == 1 &&
    ent M 1 0 (by decide) (by decide) == 1 && ent M 1 1 (by decide) (by decide) == 0)

/-- `det M ≠ 0` over `GF(3)`. -/
def isUnit (M : M2) : Bool :=
  ent M 0 0 (by decide) (by decide) * ent M 1 1 (by decide) (by decide) -
    ent M 0 1 (by decide) (by decide) * ent M 1 0 (by decide) (by decide) != 0

/-- The swap permutation, a structured (gatherable) invertible block. -/
def swapW : M2 := mk 0 1 1 0

def mul2 (A B : M2) : M2 :=
  mk (ent A 0 0 (by decide) (by decide) * ent B 0 0 (by decide) (by decide) + ent A 0 1 (by decide) (by decide) * ent B 1 0 (by decide) (by decide))
     (ent A 0 0 (by decide) (by decide) * ent B 0 1 (by decide) (by decide) + ent A 0 1 (by decide) (by decide) * ent B 1 1 (by decide) (by decide))
     (ent A 1 0 (by decide) (by decide) * ent B 0 0 (by decide) (by decide) + ent A 1 1 (by decide) (by decide) * ent B 1 0 (by decide) (by decide))
     (ent A 1 0 (by decide) (by decide) * ent B 0 1 (by decide) (by decide) + ent A 1 1 (by decide) (by decide) * ent B 1 1 (by decide) (by decide))

/-- `mul2` is the `Mat` product (so the enumeration below is about the same multiplication as the bijection). -/
theorem mul2_eq_mat_mul (A B : M2) : mul2 A B = A * B := by
  apply mat_ext; intro i j
  show mul2 A B i j = ringSum 2 (fun t => A i t * B t j)
  rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩ <;>
    first | (exfalso; omega) | (simp only [mul2, mk, ent, ringSum]; try rw [Semiring.add_zero])

/-- **`GF(3)`, `r = 2`**: `swap · S` is a permutation matrix for exactly as many `S` as `S` itself (`2` of `81`), and
    for exactly as many invertible `S` (`2` of the `48` units). The randomized structured block is gatherable no more
    often than a uniformly random block. -/
theorem randomized_permutation_block_is_gatherable_no_more_often_than_random :
    allM2.length = 81 ∧
    (allM2.filter fun S => isPerm (mul2 swapW S)).length = (allM2.filter isPerm).length ∧
    (allM2.filter isPerm).length = 2 ∧
    (allM2.filter isUnit).length = 48 ∧
    (allM2.filter fun S => isUnit S && isPerm (mul2 swapW S)).length = (allM2.filter fun S => isUnit S && isPerm S).length := by
  decide +kernel

/-- **#tooth**: without the randomizer the mined block is `W` itself, a permutation, so a miner gathers instead of
    multiplying, every time. -/
theorem tooth_unrandomized_permutation_is_gatherable : isPerm swapW = true := by decide

/-- **#tooth**: a zero block stays zero under the randomizer, so the verifier's rank check on the opened block is still
    needed. -/
def zeroMat [Semiring R] (r : Nat) : Mat R r r := fun _ _ => 0

theorem tooth_zero_block_not_rescued [Semiring R] {r : Nat} (S : Mat R r r) :
    zeroMat (R := R) r * S = zeroMat r := by
  apply mat_ext; intro i j
  show ringSum r (fun t => (0 : R) * S t j) = 0
  rw [ringSum_congr (g := fun _ => (0 : R)) (fun t => Semiring.zero_mul _)]
  exact ringSum_zero r

end Hfhss.DarkPouw.WeightRandomizer
