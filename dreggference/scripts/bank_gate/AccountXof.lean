-- SPDX-License-Identifier: AGPL-3.0-or-later
import Std
/-!
The EVM compressor runs six independent 32-bit states inside one 256-bit
word. Each lane has eight internal guard bits. These lemmas justify the
addition spacing and four masked rotate constants in AccountXof.sol (retired; in Git at fe6d9a543).
They do not verify the Solidity compiler, schedule or complete BLAKE3.
-/
namespace AccountXof
set_option autoImplicit false

def packed (a b c d e f : Nat) :=
  a + 2^40*b + 2^80*c + 2^120*d + 2^160*e + 2^200*f

def bounded (a b c d e f : Nat) (limit : Nat) :=
  a < limit ∧ b < limit ∧ c < limit ∧ d < limit ∧ e < limit ∧ f < limit

/-- At most 1+2*14 words contribute to a lane before the final mask. -/
theorem no_carry {a b c d e f : Nat} (h : bounded a b c d e f (29 * 2^32)) :
    let w := packed a b c d e f
    w < 2^256 ∧ w % 2^40 = a ∧ w / 2^40 % 2^40 = b ∧
    w / 2^80 % 2^40 = c ∧ w / 2^120 % 2^40 = d ∧
    w / 2^160 % 2^40 = e ∧ w / 2^200 % 2^40 = f := by
  simp [packed,bounded] at *
  omega

theorem add_lanes (a b c d e f g h i j k l : Nat) :
    packed a b c d e f + packed g h i j k l =
    packed (a+g) (b+h) (c+i) (d+j) (e+k) (f+l) := by
  simp [packed]
  omega

abbrev W := BitVec 256

def rot (x : W) (n : Nat) (lo hi : W) :=
  ((x >>> n) &&& lo) ||| ((x <<< (32-n)) &&& hi)

def mask : W := 0xffffffff00ffffffff00ffffffff00ffffffff00ffffffff00ffffffff

def masks (n : Nat) (lo hi : W) : Prop :=
  lo ||| hi = mask ∧
  ∀ lane : Fin 6, ∀ bit : Fin 32,
    lo.getLsbD (40 * lane.val + bit.val) = decide (bit.val < 32 - n) ∧
    hi.getLsbD (40 * lane.val + bit.val) = decide (32 - n ≤ bit.val)

def agrees (x y : W) (n : Nat) : Prop :=
  (∀ lane : Fin 6, y.extractLsb' (40 * lane.val) 32 =
    (x.extractLsb' (40 * lane.val) 32).rotateRight n) ∧ y &&& mask = y

theorem rotate (x lo hi : W) (n : Nat) (small : n < 32) (h : masks n lo hi) :
    agrees x (rot x n lo hi) n := by
  constructor
  · intro lane
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    have ⟨a,b⟩ := h.2 lane ⟨i,bound⟩
    simp only [rot, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt small, a, b]
    have hl := lane.isLt
    by_cases test : i < 32-n
    · have eq : n + (40 * lane.val + i) = 40 * lane.val + (n + i) := by omega
      simp [test,bound,eq,show n+i < 32 by omega,show ¬32-n ≤ i by omega]
    · have eq : 40 * lane.val + i - (32 - n) = 40 * lane.val + (i - (32-n)) := by omega
      simp [test,bound,eq,show 32-n ≤ i by omega,show 40*lane.val+i < 256 by omega,
        show ¬40*lane.val+i < 32-n by omega,show i-(32-n) < 32 by omega]
  · rw [← h.1]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [rot,BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases lo.getLsbD i <;> cases hi.getLsbD i <;> simp

set_option maxHeartbeats 5000000
theorem rot16 (x : W) : agrees x (rot x 16
    0xffff000000ffff000000ffff000000ffff000000ffff000000ffff
    0xffff000000ffff000000ffff000000ffff000000ffff000000ffff0000) 16 := by
  apply rotate _ _ _ _ (by decide)
  unfold masks
  decide +kernel

theorem rot12 (x : W) : agrees x (rot x 12
    0xfffff00000fffff00000fffff00000fffff00000fffff00000fffff
    0xfff0000000fff0000000fff0000000fff0000000fff0000000fff00000) 12 := by
  apply rotate _ _ _ _ (by decide)
  unfold masks
  decide +kernel

theorem rot8 (x : W) : agrees x (rot x 8
    0xffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff
    0xff00000000ff00000000ff00000000ff00000000ff00000000ff000000) 8 := by
  apply rotate _ _ _ _ (by decide)
  unfold masks
  decide +kernel

theorem rot7 (x : W) : agrees x (rot x 7
    0x1ffffff0001ffffff0001ffffff0001ffffff0001ffffff0001ffffff
    0xfe00000000fe00000000fe00000000fe00000000fe00000000fe000000) 7 := by
  apply rotate _ _ _ _ (by decide)
  unfold masks
  decide +kernel

#print axioms rot16
#print axioms rot12
#print axioms rot8
#print axioms rot7
#print axioms add_lanes
#print axioms no_carry
end AccountXof
