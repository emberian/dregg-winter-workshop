-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedAlg
import Dsig.Tactics.KernelDecide
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Piop.BinaryRouter`: shifts and sub-word stores as bit routings

Magnetar (Setty 2026, section 5.4) writes a shift, and the increment of a store into a 64-bit word, as

    Y(o) = Σ_h Σ_u X(u) Q(h) R(o, u, h),

`X` the source bits, `Q` the selector of the routing in use and `R` a public table of bits. This file
defines the two tables and proves what the sums are:

* `shift64_routing_exact`: with `h = amount + 64 kind` selected, bit `o` of `x <<< s`, `x >>> s` or the
  arithmetic shift `x.sshiftRight s`;
* `subwordStore_xor_increment_exact`: with `h = log₂ bytes + 4 offset` selected, bit `o` of
  `old ^^^ new`, where `new` is the old word with the store's bytes replaced (`storeWord`);
* `router_idle`: with nothing selected, zero.

The sums are over any commutative ring, of characteristic two for the store. The file is about the
tables. It does not state the soundness of the sum-check that reduces the identity to evaluations.
-/

namespace Dsig.Piop.Router

set_option autoImplicit false

open CommRingOps LawfulCommRing Dsig.Piop.Twist Dsig.Piop.Twist.Shared

/-! ## 1. The tables -/

inductive ShiftKind where
  | left | right | arithmeticRight
deriving DecidableEq

/-- The kind's digit of the routing index. The fourth value routes nothing. -/
def ShiftKind.code : ShiftKind → Nat
  | .left => 0
  | .right => 1
  | .arithmeticRight => 2

def ShiftKind.apply : ShiftKind → BitVec 64 → Nat → BitVec 64
  | .left, x, s => x <<< s
  | .right, x, s => x >>> s
  | .arithmeticRight, x, s => x.sshiftRight s

/-- `h = amount + 64 kind`: output bit `o` reads source bit `u`. -/
def shiftR (o u h : Nat) : Bool :=
  if h / 64 = 0 then decide (o = u + h % 64)
  else if h / 64 = 1 then decide (u = o + h % 64)
  else if h / 64 = 2 then decide (u = min (o + h % 64) 63)
  else false

/-- Byte `o / 8` is written by a store of `2^(h % 4)` bytes from byte `h / 4`. -/
def inStore (o h : Nat) : Bool := decide (h / 4 ≤ o / 8 ∧ o / 8 < h / 4 + 2 ^ (h % 4))

/-- `h = log₂ bytes + 4 offset`: inside the store, output bit `o` reads bit `o` of the old word (source
bits `0..64`) and bit `o - 8 offset` of the register (source bits `64..128`). -/
def storeR (o u h : Nat) : Bool := inStore o h && (decide (u = o) || decide (u = 64 + (o - 8 * (h / 4))))

/-- The low `8 bytes` bits set. -/
def byteMask (bytes : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ (8 * bytes) - 1)

/-- The old word with `bytes` bytes from byte `offset` replaced by the low bytes of `src`. -/
def storeWord (old src : BitVec 64) (bytes offset : Nat) : BitVec 64 :=
  (old &&& ~~~(byteMask bytes <<< (8 * offset))) ||| ((src &&& byteMask bytes) <<< (8 * offset))

/-- The source bits of a store: the old word, then the register. -/
def storeSource (old src : BitVec 64) (u : Nat) : Bool := if u < 64 then old.getLsbD u else src.getLsbD (u - 64)

section Sums

variable {R : Type} [LawfulCommRing R]

/-- `Σ_h Σ_u X(u) Q(h) R(o, u, h)`. -/
def routed (Rt : Nat → Nat → Nat → Bool) (U H : Nat) (X : Nat → Bool) (Q : Nat → R) (o : Nat) : R :=
  sumTo (fun h => sumTo (fun u => mul (mul (bitVal (X u)) (Q h)) (bitVal (Rt o u h))) U) H

/-- Nothing selected: the output is zero. -/
theorem router_idle (Rt : Nat → Nat → Nat → Bool) (U H : Nat) (X : Nat → Bool) (Q : Nat → R) (o : Nat)
    (hQ : ∀ h, h < H → Q h = zero) : routed Rt U H X Q o = zero := by
  refine sumTo_eq_zero _ (fun h hh => sumTo_eq_zero _ (fun u _ => ?_))
  rw [hQ h hh, LawfulCommRing.mul_zero, LawfulCommRing.zero_mul]

/-- Routing `h₀` selected: the sum over the sources that `h₀` reads. -/
theorem routed_selected (Rt : Nat → Nat → Nat → Bool) (U H : Nat) (X : Nat → Bool) (Q : Nat → R) (o h₀ : Nat)
    (hh : h₀ < H) (hQ : ∀ h, h < H → Q h = bitVal (decide (h = h₀))) :
    routed Rt U H X Q o = sumTo (fun u => bitVal (X u && Rt o u h₀)) U := by
  have h1 : routed Rt U H X Q o
      = sumTo (fun h => sumTo (fun u => mul (mul (bitVal (X u)) (bitVal (decide (h = h₀)))) (bitVal (Rt o u h))) U) H :=
    sumTo_congr _ (fun h hh => by simp only [hQ h hh])
  rw [h1, sumTo_single _ h₀ (fun h hne => sumTo_eq_zero _ (fun u _ => by
    rw [decide_eq_false hne]
    show mul (mul _ zero) _ = zero
    rw [LawfulCommRing.mul_zero, LawfulCommRing.zero_mul])) H hh]
  refine sumTo_congr _ (fun u _ => ?_)
  rw [decide_eq_true rfl, bitVal_mul, bitVal_mul, Bool.and_true]

/-- One source read. -/
theorem sum_one (X P : Nat → Bool) (a U : Nat) (ha : a < U) (hP : ∀ u, u < U → P u = decide (u = a)) :
    sumTo (fun u => (bitVal (X u && P u) : R)) U = bitVal (X a) := by
  have h1 : sumTo (fun u => (bitVal (X u && P u) : R)) U = sumTo (fun u => bitVal (X u && decide (u = a))) U :=
    sumTo_congr _ (fun u hu => by rw [hP u hu])
  rw [h1, sumTo_single _ a (fun u hne => by simp [hne, bitVal]) U ha]
  simp

theorem sum_none (X P : Nat → Bool) (U : Nat) (hP : ∀ u, u < U → P u = false) :
    sumTo (fun u => (bitVal (X u && P u) : R)) U = zero :=
  sumTo_eq_zero _ (fun u hu => by rw [hP u hu, Bool.and_false]; rfl)

/-! ## 2. Shifts -/

/-- **The shift table is the shift**, for every kind, amount, source word and output bit. -/
theorem shift64_routing_exact (k : ShiftKind) (x : BitVec 64) (s o : Nat) (hs : s < 64) (ho : o < 64)
    (Q : Nat → R) (hQ : ∀ h, h < 256 → Q h = bitVal (decide (h = s + 64 * k.code))) :
    routed shiftR 64 256 x.getLsbD Q o = bitVal ((k.apply x s).getLsbD o) := by
  rw [routed_selected shiftR 64 256 x.getLsbD Q o (s + 64 * k.code) (by cases k <;> simp only [ShiftKind.code] <;> omega) hQ]
  have hmod : (s + 64 * k.code) % 64 = s := by omega
  have hdiv : (s + 64 * k.code) / 64 = k.code := by omega
  cases k with
  | left =>
    have hR : ∀ u, shiftR o u (s + 64 * ShiftKind.left.code) = decide (o = u + s) := fun u => by
      simp [shiftR, ShiftKind.code, Nat.mod_eq_of_lt hs, Nat.div_eq_of_lt hs]
    by_cases h : s ≤ o
    · rw [sum_one x.getLsbD _ (o - s) 64 (by omega) (fun u _ => by rw [hR]; apply decide_eq_decide.mpr; omega)]
      simp [ShiftKind.apply, BitVec.getLsbD_shiftLeft, ho, Nat.not_lt.mpr h]
      rfl
    · rw [sum_none x.getLsbD _ 64 (fun u _ => by rw [hR]; exact decide_eq_false (by omega))]
      simp [ShiftKind.apply, BitVec.getLsbD_shiftLeft, Nat.lt_of_not_le h, bitVal]
  | right =>
    have hR : ∀ u, shiftR o u (s + 64 * ShiftKind.right.code) = decide (u = o + s) := fun u => by
      simp only [shiftR, hmod, hdiv]; simp [ShiftKind.code]
    by_cases h : o + s < 64
    · rw [sum_one x.getLsbD _ (o + s) 64 h (fun u _ => hR u)]
      simp [ShiftKind.apply, BitVec.getLsbD_ushiftRight, Nat.add_comm]
    · rw [sum_none x.getLsbD _ 64 (fun u _ => by rw [hR]; exact decide_eq_false (by omega))]
      have : x.getLsbD (s + o) = false := BitVec.getLsbD_of_ge x _ (by omega)
      simp [ShiftKind.apply, BitVec.getLsbD_ushiftRight, this, bitVal]
  | arithmeticRight =>
    have hR : ∀ u, shiftR o u (s + 64 * ShiftKind.arithmeticRight.code) = decide (u = min (o + s) 63) := fun u => by
      simp only [shiftR, hmod, hdiv]; simp [ShiftKind.code]
    rw [sum_one x.getLsbD _ (min (o + s) 63) 64 (by omega) (fun u _ => hR u)]
    congr 1
    show _ = (x.sshiftRight s).getLsbD o
    rw [BitVec.getLsbD_sshiftRight, decide_eq_false (by omega : ¬ 64 ≤ o), Bool.not_false, Bool.true_and]
    by_cases h : s + o < 64
    · rw [ite_eq_left h]; congr 1; omega
    · rw [ite_eq_right h, BitVec.msb_eq_getLsbD_last]; congr 1; omega

/-- The amount as two fields of eight positions and the kind as a field of four: the product of the
three selectors is the selector of `lo + 8 hi + 64 kind`. -/
theorem shift_selector_factors (lo hi k h : Nat) (hlo : lo < 8) (hhi : hi < 8) :
    mul (mul (bitVal (decide (h % 8 = lo)) : R) (bitVal (decide (h / 8 % 8 = hi)))) (bitVal (decide (h / 64 = k)))
      = bitVal (decide (h = lo + 8 * hi + 64 * k)) := by
  rw [bitVal_mul, bitVal_mul]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-! ## 3. Stores -/

theorem byteMask_getLsbD (bytes i : Nat) (hi : i < 64) : (byteMask bytes).getLsbD i = decide (i < 8 * bytes) := by
  unfold byteMask
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]

/-- Bit `o` of the word a store leaves. -/
theorem storeWord_getLsbD (old src : BitVec 64) (bytes offset o : Nat) (ho : o < 64) :
    (storeWord old src bytes offset).getLsbD o
      = if offset ≤ o / 8 ∧ o / 8 < offset + bytes then src.getLsbD (o - 8 * offset) else old.getLsbD o := by
  unfold storeWord
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    byteMask_getLsbD bytes (o - 8 * offset) (by omega), ho, decide_true, Bool.true_and]
  by_cases h1 : o < 8 * offset
  · rw [ite_eq_right (by omega)]; simp [h1]
  · by_cases h2 : o - 8 * offset < 8 * bytes
    · rw [ite_eq_left (by omega)]; simp [h1, h2]
    · rw [ite_eq_right (by omega)]; simp [h1, h2]

/-- Two different sources read. -/
theorem sum_two (X : Nat → Bool) (a b U : Nat) (ha : a < U) (hb : b < U) (hab : a ≠ b) :
    sumTo (fun u => (bitVal (X u && (decide (u = a) || decide (u = b))) : R)) U = add (bitVal (X a)) (bitVal (X b)) := by
  have h : ∀ u, (bitVal (X u && (decide (u = a) || decide (u = b))) : R)
      = add (bitVal (X u && decide (u = a))) (bitVal (X u && decide (u = b))) := fun u => by
    by_cases h1 : u = a
    · have h2 : u ≠ b := fun h => hab (h1.symm.trans h)
      simp [h1, hab, bitVal, LawfulCommRing.add_zero]
    · simp [h1, bitVal, LawfulCommRing.zero_add]
  rw [sumTo_congr (g := fun u => add (bitVal (X u && decide (u = a))) (bitVal (X u && decide (u = b)))) _ (fun u _ => h u),
    sumTo_add, sum_one X _ a U ha (fun _ _ => rfl), sum_one X _ b U hb (fun _ _ => rfl)]

theorem bitVal_add_char2 (h2 : Char2 R) (p q : Bool) : add (bitVal p : R) (bitVal q) = bitVal (p ^^ q) := by
  cases p <;> cases q
  · exact LawfulCommRing.add_zero _
  · exact LawfulCommRing.zero_add _
  · exact LawfulCommRing.add_zero _
  · exact h2

/-- **The store table gives the increment**: for a store of 1, 2, 4 or 8 bytes inside the word, bit `o`
of the old word XOR the new one. -/
theorem subwordStore_xor_increment_exact (h2 : Char2 R) (old src : BitVec 64) (log offset o : Nat)
    (hlog : log < 4) (hin : offset + 2 ^ log ≤ 8) (ho : o < 64)
    (Q : Nat → R) (hQ : ∀ h, h < 32 → Q h = bitVal (decide (h = log + 4 * offset))) :
    routed storeR 128 32 (storeSource old src) Q o
      = bitVal ((old ^^^ storeWord old src (2 ^ log) offset).getLsbD o) := by
  have hpos : 0 < 2 ^ log := Nat.pow_pos (by omega)
  have hmod : (log + 4 * offset) % 4 = log := by omega
  have hdiv : (log + 4 * offset) / 4 = offset := by omega
  rw [routed_selected storeR 128 32 _ Q o (log + 4 * offset) (by omega) hQ, BitVec.getLsbD_xor,
    storeWord_getLsbD old src _ _ o ho]
  simp only [storeR, inStore, hmod, hdiv]
  by_cases h : offset ≤ o / 8 ∧ o / 8 < offset + 2 ^ log
  · rw [ite_eq_left h]
    simp only [decide_eq_true h, Bool.true_and]
    rw [sum_two _ o (64 + (o - 8 * offset)) 128 (by omega) (by omega) (by omega), bitVal_add_char2 h2]
    have e1 : storeSource old src o = old.getLsbD o := ite_eq_left ho
    have e2 : storeSource old src (64 + (o - 8 * offset)) = src.getLsbD (o - 8 * offset) := by
      unfold storeSource; rw [ite_eq_right (by omega)]; congr 1; omega
    rw [e1, e2]
  · rw [ite_eq_right h, sum_none _ _ 128 (fun u _ => by rw [decide_eq_false h, Bool.false_and]), Bool.xor_self]
    rfl

end Sums

/-! ## 4. Outputs the tables refuse -/

section Teeth

/-- The selector of one routing over `GF(2)`. -/
def pick (h₀ : Nat) : Nat → Bool := fun h => decide (h = h₀)

local instance : LawfulCommRing Bool := boolRing

/-- An arithmetic shift of a negative word by 9 sets bit 60; the logical shift's clear bit is refused. -/
#tooth tooth_wrong_fill_bit :
    routed shiftR 64 256 (BitVec.getLsbD (0x8000000000000000#64)) (pick (9 + 128)) 60
        ≠ (bitVal ((0x8000000000000000#64 >>> 9).getLsbD 60) : Bool) := by kernel_decide

/-- A halfword store at byte 4 leaves byte 6 alone: an increment that clears bit 48 is refused. -/
#tooth tooth_out_of_lane_clobber :
    (0xFFFFFFFFFFFFFFFF#64).getLsbD 48 = true ∧
      routed storeR 128 32 (storeSource 0xFFFFFFFFFFFFFFFF#64 0#64) (pick (1 + 4 * 4)) 48 ≠ (true : Bool) := by
  kernel_decide

/-- Two amounts at once satisfy no shift: `x ⊕ (x <<< 1)` for `x = 3` is `5`, bit 1 clear, while both
`x <<< 0` and `x <<< 1` have it set. The selector has to be one-hot. -/
#tooth tooth_two_amounts_route_to_neither :
    routed shiftR 64 256 (BitVec.getLsbD 3#64) (fun h => decide (h = 0) || decide (h = 1)) 1 = false
      ∧ (3#64 <<< 0).getLsbD 1 = true ∧ (3#64 <<< 1).getLsbD 1 = true := by kernel_decide

end Teeth

#assert_std_axioms router_idle routed_selected shift64_routing_exact shift_selector_factors storeWord_getLsbD
  subwordStore_xor_increment_exact tooth_wrong_fill_bit tooth_out_of_lane_clobber
  tooth_two_amounts_route_to_neither

end Dsig.Piop.Router
