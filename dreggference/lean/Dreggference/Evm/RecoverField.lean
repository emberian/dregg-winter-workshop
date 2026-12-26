-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.RecoverAgrees
import Dsig.Sidecar.ParityLinkSound
import Dsig.Tactics.StdAxioms

/-! # Canonical coordinates for the two recovery programs

Jaune stores a natural in a FieldElement. Embedding a Fin into it gives
canonical arguments to every operation, including the equality tests.
Jaune's recursion returns both Bézout coefficients. Dsig's carries the
linear combination down the recursion. They agree even for zero. -/
namespace Dreggference.Evm.TxSig.Coordinates
open Jaune Dsig.Emit.P256 Dsig.Sidecar.ParityLinkSound
set_option autoImplicit false

theorem coefficients (x y : Nat) (h : x < y) (a b : Int) :
    (xgcd y x a b).2 = (extendedEuclidean x y).1 * b + (extendedEuclidean x y).2.1 * a := by
  rw [extendedEuclidean, xgcd]
  by_cases hx : x = 0
  · subst x; simp
  · have hp := Nat.pos_of_ne_zero hx
    have hy : y > 0 := Nat.lt_trans hp h
    simp only [hx, hp, hy, h, ↓reduceDIte]
    rw [coefficients (y % x) x (Nat.mod_lt _ hp)]
    grind
termination_by x
decreasing_by exact Nat.mod_lt _ hp

theorem inverse_val {m x : Nat} (h : x < m) :
    (FieldElement.inv (⟨x⟩ : FieldElement m)).val = invMod x m := by
  unfold FieldElement.inv invMod
  simp only [Nat.mod_eq_of_lt h, coefficients x m h, Int.mul_one, Int.mul_zero, Int.add_zero]
  have hn := Int.emod_nonneg (extendedEuclidean x m).1 (show (m : Int) ≠ 0 by omega)
  omega

variable {m : Nat} [NeZero m]

def put (a : Fin m) : FieldElement m := ⟨a.val⟩

@[simp] theorem put_eq {a b : Fin m} : put a = put b ↔ a = b :=
  ⟨fun h => Fin.ext (congrArg FieldElement.val h), congrArg put⟩

theorem put_nat (k : Nat) : (FieldElement.ofNat k : FieldElement m) = put (Fin.ofNat m k) := rfl

theorem put_zero : (0 : FieldElement m) = put 0 := by
  change FieldElement.mk (0 % m) = _
  rw [Nat.zero_mod]; rfl

theorem put_two : (2 : FieldElement m) = put 2 := rfl
theorem put_three : (3 : FieldElement m) = put 3 := rfl

theorem put_mul (a b : Fin m) : put a * put b = put (a * b) := rfl
theorem put_add (a b : Fin m) : put a + put b = put (a + b) := rfl

theorem put_sub (a b : Fin m) : put a - put b = put (a - b) := by
  have le : b.val ≤ m + a.val := by omega
  show FieldElement.mk (Int.natAbs (((a.val : Int) - b.val) % m)) =
    FieldElement.mk ((m - b.val + a.val) % m)
  congr 1
  rw [show m - b.val + a.val = m + a.val - b.val by omega]
  have hm : (m : Int) ≠ 0 := by omega
  have hn := Int.emod_nonneg ((a.val : Int) - b.val) hm
  have he : (((m + a.val - b.val) % m : Nat) : Int) =
      ((a.val : Int) - b.val) % m := by
    rw [Int.natCast_emod, Int.ofNat_sub le, Int.natCast_add,
      show (m : Int) + a.val - b.val = (a.val : Int) - b.val + m by omega,
      Int.add_emod_right]
  omega

theorem inverse_lt (a : Fin m) : invMod a.val m < m := by
  have hp : 0 < (m : Int) := by have := a.isLt; omega
  unfold invMod
  have := Int.emod_lt_of_pos (xgcd m (a.val % m) 0 1).2 hp
  omega

def reciprocal (a : Fin m) : Fin m := ⟨invMod a.val m, inverse_lt a⟩

theorem put_inv (a : Fin m) : FieldElement.inv (put a) = put (reciprocal a) := by
  exact congrArg (FieldElement.mk (p := m)) (inverse_val a.isLt)

theorem reciprocal_mul (hp : Dsig.Sidecar.Prime.IsPrime m) {a : Fin m} (ha : a ≠ 0) :
    a * reciprocal a = 1 := by
  have hv := congrArg Fin.val (finInv_mul hp ha)
  rw [Fin.val_mul, fin_one_val hp.two_le] at hv
  apply Fin.ext
  rw [Fin.val_mul, fin_one_val hp.two_le]
  exact invMod_spec hp.two_le hv

#assert_std_axioms coefficients inverse_val put_sub put_inv reciprocal_mul
end Dreggference.Evm.TxSig.Coordinates
