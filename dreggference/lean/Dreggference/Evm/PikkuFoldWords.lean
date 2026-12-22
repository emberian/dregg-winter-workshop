-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSeam

/-!
## The word operations in the PikkuFold range checks

Indices in a reversed word count from its least significant bit. Each 49-byte
record uses two loads at byte offsets 0 and 24. The high four limbs start
four bits into the second window (24 * 8 + 4 = 4 * 49).
-/

namespace Dreggference.Evm.PikkuFoldSeam
open Jaune Dreggference.Evm EvmDsl Straight
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384


def swapMask (k : Nat) := (2^256 - 1) / (2^k + 1)

def swapGroups (k x : Nat) :=
  (swapMask k &&& (x >>> k)) ||| (((swapMask k &&& x) <<< k) % 2^256)

def bswap256 (x : Nat) :=
  let y := swapGroups 64 (swapGroups 32 (swapGroups 16 (swapGroups 8 x)))
  (y >>> 128) ||| ((y <<< 128) % 2^256)

private def source (k i : Nat) := if (swapMask k).testBit i then k + i else i - k

private def MaskOk (k : Nat) : Prop :=
  ∀ i : Fin 256, source k i.val < 256 ∧
    (decide (i.val ≥ k) && (swapMask k).testBit (i.val - k)) =
      !((swapMask k).testBit i.val)

private instance (k : Nat) : Decidable (MaskOk k) := by unfold MaskOk; infer_instance

private theorem stage_bit {k : Nat} (ok : MaskOk k) (x i : Nat) (hi : i < 256) :
    (swapGroups k x).testBit i = x.testBit (source k i) := by
  have eq := (ok ⟨i,hi⟩).2
  simp only [swapGroups, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, decide_eq_true hi, Bool.true_and]
  rw [← Bool.and_assoc, eq]
  unfold source
  cases (swapMask k).testBit i <;> simp

private theorem stage_lt (x k : Nat) : swapGroups k x < 2^256 := by
  apply or_lt _ (Nat.mod_lt _ (by decide))
  apply and_lt
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide : 2^256 - 1 < 2^256)

theorem bswap256_lt (x : Nat) : bswap256 x < 2^256 :=
  or_lt (shr_lt _ (stage_lt _ _)) (Nat.mod_lt _ (by decide))

private def halfIndex (i : Nat) := if i < 128 then 128 + i else i - 128

private theorem half_bit (x i : Nat) (hx : x < 2^256) (hi : i < 256) :
    ((x >>> 128) ||| ((x <<< 128) % 2^256)).testBit i = x.testBit (halfIndex i) := by
  simp only [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, decide_eq_true hi, Bool.true_and, halfIndex]
  split
  · simp [show ¬ i ≥ 128 by omega]
  · have h := Nat.testBit_lt_two_pow (i := 128+i)
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h, show i ≥ 128 by omega]

/-- The masks implement byte reversal on every input, including the
    unaligned loads of the second half of a packed element. -/
theorem bswap256_bit (x i : Nat) (hi : i < 256) :
    (bswap256 x).testBit i = x.testBit ((31 - i / 8) * 8 + i % 8) := by
  have h64 : MaskOk 64 := by decide
  have h32 : MaskOk 32 := by decide
  have h16 : MaskOk 16 := by decide
  have h8 : MaskOk 8 := by decide
  have idx : ∀ j : Fin 256,
      source 8 (source 16 (source 32 (source 64 (halfIndex j.val)))) =
      (31 - j.val / 8) * 8 + j.val % 8 := by decide
  have a : halfIndex i < 256 := by unfold halfIndex; split <;> omega
  have b := (h64 ⟨_,a⟩).1
  have c := (h32 ⟨_,b⟩).1
  have d := (h16 ⟨_,c⟩).1
  unfold bswap256
  rw [half_bit _ _ (stage_lt _ _) hi, stage_bit h64 _ _ a, stage_bit h32 _ _ b,
    stage_bit h16 _ _ c, stage_bit h8 _ _ d, idx ⟨i,hi⟩]

def limb49 (x j i : Nat) := (x >>> (4*j + 49*i)) &&& pkfQ49Mask

theorem limb49_lt (x j i : Nat) : limb49 x j i < 2^49 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide : pkfQ49Mask < 2^49)

def lanes (x j : Nat) := swarPack4 (limb49 x j 0) (limb49 x j 1) (limb49 x j 2) (limb49 x j 3)

private theorem pack_lt {a b c d : Nat} (ha : a ≤ 2^50) (hb : b ≤ 2^50)
    (hc : c ≤ 2^50) (hd : d ≤ 2^50) : swarPack4 a b c d < 2^256 := by
  have hm : swarPack4 (2^50) (2^50) (2^50) (2^50) < 2^256 := by decide
  apply Nat.lt_of_le_of_lt _ hm
  unfold swarPack4
  simp only [Nat.shiftLeft_eq]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add ha (Nat.mul_le_mul_right (2^64) hb)) (Nat.mul_le_mul_right (2^128) hc))
    (Nat.mul_le_mul_right (2^192) hd)

theorem lanes_lt (x j : Nat) : lanes x j < 2^256 := by
  have h (i : Nat) : limb49 x j i ≤ 2^50 :=
    Nat.le_trans (Nat.le_of_lt (limb49_lt x j i)) (by decide)
  exact pack_lt (h 0) (h 1) (h 2) (h 3)

private theorem pack_or {a b c d : Nat} (ha : a < 2^49) (hb : b < 2^49)
    (hc : c < 2^49) (hd : d < 2^49) :
    a ||| (((b <<< 64) % 2^256) ||| (((c <<< 128) % 2^256) ||| ((d <<< 192) % 2^256))) =
      swarPack4 a b c d := by
  have h1 : a < 2^64 := by omega
  have h2 : a + (b <<< 64) < 2^128 := by rw [Nat.shiftLeft_eq]; omega
  have h3 : a + (b <<< 64) + (c <<< 128) < 2^192 := by simp only [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt (show b <<< 64 < 2^256 by rw [Nat.shiftLeft_eq]; omega),
      Nat.mod_eq_of_lt (show c <<< 128 < 2^256 by rw [Nat.shiftLeft_eq]; omega),
      Nat.mod_eq_of_lt (show d <<< 192 < 2^256 by rw [Nat.shiftLeft_eq]; omega),
      ← Nat.or_assoc, ← Nat.or_assoc, Nat.or_comm a, ← Nat.shiftLeft_add_eq_or_of_lt h1,
      Nat.add_comm _ a, Nat.or_comm (a + _), ← Nat.shiftLeft_add_eq_or_of_lt h2,
      Nat.add_comm _ (a + _), Nat.or_comm (_ + _), ← Nat.shiftLeft_add_eq_or_of_lt h3,
      Nat.add_comm]
  rfl

theorem lanes_eq (x j : Nat) :
    lanes x j = limb49 x j 0 ||| (((limb49 x j 1 <<< 64) % 2^256) |||
      (((limb49 x j 2 <<< 128) % 2^256) ||| ((limb49 x j 3 <<< 192) % 2^256))) :=
  (pack_or (limb49_lt _ _ _) (limb49_lt _ _ _) (limb49_lt _ _ _) (limb49_lt _ _ _)).symm

theorem carry49 {x : Nat} (h : x < 2^49) :
    (x + 2911) &&& (1 <<< 49) = 0 ↔ x < pkfQ49 := by
  rw [land_bit49_lane, show (1 <<< 49 : Nat) = 2^49 by decide,
    show pkfQ49 = 2^49 - 2911 by decide]
  split <;> omega

private theorem pack_zero (a b c d : Nat) :
    swarPack4 a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have sum_zero (w x y z : Nat) : w + x + y + z = 0 ↔ w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by omega
  exact (sum_zero a (b <<< 64) (c <<< 128) (d <<< 192)).trans
    (and_congr Iff.rfl (and_congr Nat.shiftLeft_eq_zero_iff
      (and_congr Nat.shiftLeft_eq_zero_iff Nat.shiftLeft_eq_zero_iff)))

private theorem add_carry_const (a b c d : Nat) :
    swarPack4 a b c d + swarC49_4 = swarPack4 (a+2911) (b+2911) (c+2911) (d+2911) :=
  swarPack4_add a b c d 2911 2911 2911 2911

private theorem below64 {x : Nat} (h : x < 2^49) : x+2911 < 1 <<< 64 := by
  rw [Nat.shiftLeft_eq]; omega

private theorem carries_four {a b c d : Nat} (ha : a < 2^49) (hb : b < 2^49)
    (hc : c < 2^49) (hd : d < 2^49) :
    (wadd (swarPack4 a b c d) swarC49_4 &&& swarBit49_4) = 0 ↔
      a < pkfQ49 ∧ b < pkfQ49 ∧ c < pkfQ49 ∧ d < pkfQ49 := by
  have small : swarPack4 (a+2911) (b+2911) (c+2911) (d+2911) < 2^256 :=
    pack_lt (by omega) (by omega) (by omega) (by omega)
  have mask := pack4_land_rep4 (a+2911) (b+2911) (c+2911) (d+2911) (1 <<< 49)
    (below64 ha) (below64 hb) (below64 hc) (below64 hd) (by decide)
  rw [wadd, add_carry_const, Nat.mod_eq_of_lt small, swarBit49_4, mask, pack_zero]
  exact and_congr (carry49 ha) (and_congr (carry49 hb) (and_congr (carry49 hc) (carry49 hd)))

def canonical4 (x j : Nat) : Prop :=
  limb49 x j 0 < pkfQ49 ∧ limb49 x j 1 < pkfQ49 ∧
  limb49 x j 2 < pkfQ49 ∧ limb49 x j 3 < pkfQ49

theorem carries_exact (x y : Nat) :
    ((wadd (lanes x 0) swarC49_4 ||| wadd (lanes y 1) swarC49_4) &&& swarBit49_4) = 0 ↔
    canonical4 x 0 ∧ canonical4 y 1 := by
  rw [Nat.and_or_distrib_right, Nat.or_eq_zero_iff]
  exact and_congr
    (carries_four (limb49_lt _ _ _) (limb49_lt _ _ _) (limb49_lt _ _ _) (limb49_lt _ _ _))
    (carries_four (limb49_lt _ _ _) (limb49_lt _ _ _) (limb49_lt _ _ _) (limb49_lt _ _ _))


/-- Absolute value of the two's complement integer in a 32-bit lane. -/
def magnitude32 (x : Nat) := if x < 2^31 then x else 2^32 - x

def signedWord (x : Nat) := (2^256 + (x ^^^ 2^31) - 2^31) % 2^256

theorem magnitude32_le (x : Nat) : magnitude32 x ≤ 2^31 := by
  unfold magnitude32; split <;> omega

theorem signedWord_eq {x : Nat} (hx : x < 2^32) :
    signedWord x = if x < 2^31 then x else 2^256 - (2^32 - x) := by
  have h := Nat.mod_add_div (x ^^^ 2^31) (2^31)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.mod_self, Nat.xor_zero,
      Nat.div_self (by decide : 0 < 2^31)] at h
  unfold signedWord
  split
  · rw [show x / 2^31 = 0 by omega, Nat.zero_xor] at h
    omega
  · rw [show x / 2^31 = 1 by omega, Nat.xor_self] at h
    omega

/-- Negation in the word ring drops out on squaring. -/
private theorem square_neg (x : Nat) (hx : x ≤ 2^256) :
    wmul (2^256 - x) (2^256 - x) = wmul x x := by
  let y := 2^256 - x
  have e : x + y = 2^256 := by unfold y; omega
  have a : (x*x + x*y) % 2^256 = 0 := by rw [← Nat.mul_add, e, Nat.mul_mod_left]
  have b : (x*y + y*y) % 2^256 = 0 := by rw [← Nat.add_mul, e, Nat.mul_mod_right]
  rw [Nat.add_mod] at a b
  change (y*y) % 2^256 = (x*x) % 2^256
  omega

theorem signed_square {x : Nat} (hx : x < 2^32) :
    wmul (signedWord x) (signedWord x) = magnitude32 x ^ 2 := by
  have h := magnitude32_le x
  have small : wmul (magnitude32 x) (magnitude32 x) = magnitude32 x ^ 2 := by
    rw [Nat.pow_two, wmul_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul h h) (by decide))]
  rw [← small, signedWord_eq hx, magnitude32]
  split
  · rfl
  · exact square_neg _ (by omega)

end Dreggference.Evm.PikkuFoldSeam

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.bswap256_bit
  Dreggference.Evm.PikkuFoldSeam.carry49
  Dreggference.Evm.PikkuFoldSeam.carries_exact
  Dreggference.Evm.PikkuFoldSeam.lanes_eq
  Dreggference.Evm.PikkuFoldSeam.signed_square
