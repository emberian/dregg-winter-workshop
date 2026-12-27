-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistFrobeniusOneHot
import Dsig.Piop.PointerLinkOneTrue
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

The sums are over any commutative ring, of characteristic two for the store.

The rest is the argument of `dsig_slab::binary_router` (`BinaryRouterCo`):

* `shiftEval_eq`, `shiftLow_eq`, `storeEval_eq`: the verifier's evaluation of `R~` (a carry chain over the six bit
  positions; the bytes of a store) is the extension of the table, at every point;
* `Router.Checks`, `Router.Claims`: the equations `verify_in` checks and the claims it returns, for a
  prover whose messages depend on the challenges so far;
* `binaryRouter_sound`: a table with a lane that is not `LaneOk` is accepted on at most an
  `error n / |S|` fraction of the challenges, `error n = (6 + n) + 2 (p + q) + 1 + D n` for `2^n`
  lanes, `p + q` routing rounds and lane rounds of degree `D`;
* `binaryRouter_complete`: when every lane is `LaneOk` the honest prover is accepted at every challenge
  whose one-hot digits avoid the roots of `1 + x + x^2`;
* `laneOk_shift`, `laneOk_store`: a lane whose selector names a shift (a store) is `LaneOk` exactly when
  its output word is the shifted word (`old ^^^ new`);
* `binaryRouter_sound_shift`, `binaryRouter_sound_store`: the bound over a tier's challenge field.

The theorems are about the interactive protocol with true claims on the committed table: the opening
of the claims, the hiding compiler and Fiat-Shamir have their own.
-/

namespace Dsig.Piop.Router

set_option autoImplicit false

open CommRingOps LawfulCommRing Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.Piop.Twist.FrobOneHot
open Dsig.Piop.PointerLink.One (bitsPt mle_bitsPt_mid twoTerms evalWith_two twoTerms_valid twoTerms_deg)

/-! ## 1. The tables -/

inductive ShiftKind where
  | left | right | arithmeticRight | rotateLeft
deriving DecidableEq

/-- The kind's digit of the routing index. -/
def ShiftKind.code : ShiftKind → Nat
  | .left => 0
  | .right => 1
  | .arithmeticRight => 2
  | .rotateLeft => 3

def ShiftKind.apply : ShiftKind → BitVec 64 → Nat → BitVec 64
  | .left, x, s => x <<< s
  | .right, x, s => x >>> s
  | .arithmeticRight, x, s => x.sshiftRight s
  | .rotateLeft, x, s => x.rotateLeft s

/-- `h = amount + 64 kind`: output bit `o` reads source bit `u`. -/
def shiftR (o u h : Nat) : Bool :=
  if h / 64 = 0 then decide (o = u + h % 64)
  else if h / 64 = 1 then decide (u = o + h % 64)
  else if h / 64 = 2 then decide (u = min (o + h % 64) 63)
  else decide (o = (u + h % 64) % 64)

/-- A 32-bit shift is a *zero-extended* word. An ISA that sign extends the result
of a W instruction does that after the shift. Arithmetic fill uses source bit 31. -/
def ShiftKind.apply32 (k : ShiftKind) (x : BitVec 64) (s : Nat) : BitVec 64 :=
  let w := x.setWidth 32
  (match k with
    | .left => w <<< s
    | .right => w >>> s
    | .arithmeticRight => w.sshiftRight s
    | .rotateLeft => w.rotateLeft s).setWidth 64

/-- Neither the old upper half nor any upper output bit participates. -/
def shiftR32 (o u h : Nat) : Bool :=
  if o ≥ 32 then false
  else if h / 32 = 0 then decide (o = u + h % 32)
  else if h / 32 = 1 then decide (u = o + h % 32 ∧ u < 32)
  else if h / 32 = 2 then decide (u = min (o + h % 32) 31)
  else decide (u = (o + (32 - h % 32)) % 32)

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
      simp [ShiftKind.apply, ho, Nat.not_lt.mpr h]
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
  | rotateLeft =>
    have hR : ∀ u, u < 64 → shiftR o u (s + 64 * ShiftKind.rotateLeft.code) = decide (u = (o + (64 - s)) % 64) := fun u hu => by
      simp only [shiftR, hmod, hdiv]
      simp only [ShiftKind.code, Nat.succ_ne_self, reduceIte, Nat.reduceEqDiff]
      exact decide_eq_decide.mpr (by omega)
    rw [sum_one x.getLsbD _ ((o + (64 - s)) % 64) 64 (Nat.mod_lt _ (by omega)) hR]
    congr 1
    show _ = (x.rotateLeft s).getLsbD o
    rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hs]
    by_cases h : o < s
    · simp only [h]; congr 1; omega
    · simp only [h, ho, decide_true, Bool.true_and]; congr 1; omega

/-- Exact low-word semantics, including an arbitrary high half of the source. -/
theorem shift32_routing_exact (k : ShiftKind) (x : BitVec 64) (s o : Nat) (hs : s < 32) (ho : o < 64)
    (Q : Nat → R) (hQ : ∀ h, h < 128 → Q h = bitVal (decide (h = s + 32 * k.code))) :
    routed shiftR32 64 128 x.getLsbD Q o = bitVal ((k.apply32 x s).getLsbD o) := by
  rw [routed_selected shiftR32 64 128 x.getLsbD Q o (s + 32 * k.code)
    (by cases k <;> simp only [ShiftKind.code] <;> omega) hQ]
  unfold ShiftKind.apply32
  rw [BitVec.getLsbD_setWidth, decide_eq_true ho, Bool.true_and]
  by_cases low : o < 32
  · have hm : (s + 32 * k.code) % 32 = s := by omega
    have hd : (s + 32 * k.code) / 32 = k.code := by omega
    simp only [shiftR32, ite_eq_right (Nat.not_le.mpr low), hm, hd]
    cases k <;> simp only [ShiftKind.code, Nat.reduceEqDiff, ↓reduceIte]
    · by_cases h : o < s
      · rw [sum_none _ _ _ (fun _ _ => decide_eq_false (by omega))]
        simp [BitVec.getLsbD_shiftLeft, h, bitVal]
      · rw [sum_one _ _ (o - s) _ (by omega) (fun _ _ => decide_eq_decide.mpr (by omega))]
        simp [BitVec.getLsbD_shiftLeft, low, h, BitVec.getLsbD_setWidth, show o - s < 32 by omega]
    · by_cases h : o + s < 32
      · rw [sum_one _ _ (o + s) _ (by omega) (fun _ _ => decide_eq_decide.mpr (by omega))]
        simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.add_comm s o, h]
      · rw [sum_none _ _ _ (fun _ _ => decide_eq_false (by omega))]
        simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.add_comm s o, h, bitVal]
    · rw [sum_one _ _ (min (o + s) 31) _ (by omega) (fun _ _ => rfl)]
      rw [BitVec.getLsbD_sshiftRight, decide_eq_false (Nat.not_le.mpr low), Bool.not_false, Bool.true_and]
      by_cases h : s + o < 32
      · rw [ite_eq_left h, BitVec.getLsbD_setWidth, decide_eq_true h, Bool.true_and]
        congr 2; omega
      · rw [ite_eq_right h, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
        rw [show min (o + s) 31 = 31 by omega]; rfl
    · rw [sum_one _ _ ((o + (32 - s)) % 32) _ (by omega) (fun _ _ => rfl)]
      rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hs]
      by_cases h : o < s
      · simp only [h, BitVec.getLsbD_setWidth, decide_eq_true (show 32 - s + o < 32 by omega), Bool.true_and]
        congr 2 <;> omega
      · simp only [h, low, decide_true, Bool.true_and, BitVec.getLsbD_setWidth, show o - s < 32 by omega]
        congr 2 <;> omega
  · rw [sum_none _ _ _ (fun _ _ => by simp [shiftR32, Nat.le_of_not_lt low]),
      BitVec.getLsbD_of_ge _ _ (by omega)]; rfl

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

/-! ## 5. The verifier evaluates the tables itself -/

section ClosedForms

variable {R : Type} [LawfulCommRing R]

/-- The extension at `x :: xs` from the even and the odd entries. -/
theorem mle_cons_split (v : Nat → R) (x : R) (xs : List R) :
    mle v (x :: xs) = add (mul (sub one x) (mle (fun j => v (2 * j)) xs)) (mul x (mle (fun j => v (2 * j + 1)) xs)) := by
  rw [Dsig.Piop.PointerLink.mle_cons, mle_sub]
  field_alg

/-- The extension of a table of three words, the second argument's variables outermost. -/
def mle3 (T : Nat → Nat → Nat → R) (as bs ts : List R) : R :=
  mle (fun b => mle (fun a => mle (fun t => T a b t) ts) as) bs

/-- `[a + b + c = t + 2^n e]` for words of `n` bits: carry `c` in, carry `e` out. -/
def addF (c e : Nat) (as bs ts : List R) : R :=
  mle3 (fun a b t => bitVal (decide (a + b + c = t + 2 ^ as.length * e))) as bs ts

/-- The shift circuit adds low bits first. Its state is (no carry, carry). -/
def addChain {R : Type} [CommRingOps R] : R → R → List R → List R → List R → R × R
  | clear, carry, a :: as, b :: bs, t :: ts =>
    let both := mul a b
    let one' := add a b
    let none' := add (add (add one a) b) both
    addChain
      (add (mul clear (add (add none' (mul none' t)) (mul one' t))) (mul carry (mul none' t)))
      (add (mul clear (add both (mul both t))) (mul carry (add (add one' (mul one' t)) (mul both t)))) as bs ts
  | clear, carry, _, _, _ => (clear, carry)

theorem mle3_cons (T : Nat → Nat → Nat → R) (a b t : R) (as bs ts : List R) :
    mle3 T (a :: as) (b :: bs) (t :: ts)
      = add (mul (sub one b) (add (mul (sub one a) (add (mul (sub one t) (mle3 (fun x y z => T (2 * x) (2 * y) (2 * z)) as bs ts))
              (mul t (mle3 (fun x y z => T (2 * x) (2 * y) (2 * z + 1)) as bs ts))))
            (mul a (add (mul (sub one t) (mle3 (fun x y z => T (2 * x + 1) (2 * y) (2 * z)) as bs ts))
              (mul t (mle3 (fun x y z => T (2 * x + 1) (2 * y) (2 * z + 1)) as bs ts))))))
          (mul b (add (mul (sub one a) (add (mul (sub one t) (mle3 (fun x y z => T (2 * x) (2 * y + 1) (2 * z)) as bs ts))
              (mul t (mle3 (fun x y z => T (2 * x) (2 * y + 1) (2 * z + 1)) as bs ts))))
            (mul a (add (mul (sub one t) (mle3 (fun x y z => T (2 * x + 1) (2 * y + 1) (2 * z)) as bs ts))
              (mul t (mle3 (fun x y z => T (2 * x + 1) (2 * y + 1) (2 * z + 1)) as bs ts)))))) := by
  simp only [mle3, mle_cons_split, mle_add, mle_scale]

theorem mle3_zero (as bs ts : List R) : mle3 (fun _ _ _ => (zero : R)) as bs ts = zero := by
  simp only [mle3, mle_const]

theorem mle3_congr {T T' : Nat → Nat → Nat → R} (as bs ts : List R) (h : ∀ a b t, T a b t = T' a b t) :
    mle3 T as bs ts = mle3 T' as bs ts := by
  have : T = T' := by funext a b t; exact h a b t
  rw [this]

theorem bitVal_congr (P Q : Prop) [Decidable P] [Decidable Q] (h : P ↔ Q) : (bitVal (decide P) : R) = bitVal (decide Q) := by
  rw [decide_eq_decide.mpr h]

theorem bitVal_of_not (P : Prop) [Decidable P] (h : ¬ P) : (bitVal (decide P) : R) = zero := by
  rw [decide_eq_false h]; rfl

theorem addF_cons (e : Nat) (a b t : R) (as bs ts : List R) :
    addF 0 e (a :: as) (b :: bs) (t :: ts)
        = add (mul (add (mul (mul (sub one a) (sub one b)) (sub one t)) (mul (add (mul a (sub one b)) (mul b (sub one a))) t)) (addF 0 e as bs ts))
            (mul (mul (mul a b) (sub one t)) (addF 1 e as bs ts))
      ∧ addF 1 e (a :: as) (b :: bs) (t :: ts)
        = add (mul (mul (mul (sub one a) (sub one b)) t) (addF 0 e as bs ts))
            (mul (add (mul (add (mul a (sub one b)) (mul b (sub one a))) (sub one t)) (mul (mul a b) t)) (addF 1 e as bs ts)) := by
  have hp : 2 ^ (a :: as).length * e = 2 * (2 ^ as.length * e) := by rw [List.length_cons, Nat.pow_succ']; exact Nat.mul_assoc _ _ _
  have z := mle3_zero as bs ts
  constructor
  · unfold addF
    rw [mle3_cons, hp]
    generalize 2 ^ as.length * e = E
    rw [mle3_congr (T := fun x y z => bitVal (decide (2 * x + 2 * y + 0 = 2 * z + 2 * E))) as bs ts (fun x y z => bitVal_congr _ (x + y + 0 = z + E) (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + 2 * y + 0 = 2 * z + 1 + 2 * E))) as bs ts (fun x y z => bitVal_of_not _ (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + 1 + 2 * y + 0 = 2 * z + 2 * E))) as bs ts (fun x y z => bitVal_of_not _ (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + 1 + 2 * y + 0 = 2 * z + 1 + 2 * E))) as bs ts (fun x y z => bitVal_congr _ (x + y + 0 = z + E) (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + (2 * y + 1) + 0 = 2 * z + 2 * E))) as bs ts (fun x y z => bitVal_of_not _ (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + (2 * y + 1) + 0 = 2 * z + 1 + 2 * E))) as bs ts (fun x y z => bitVal_congr _ (x + y + 0 = z + E) (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + 1 + (2 * y + 1) + 0 = 2 * z + 2 * E))) as bs ts (fun x y z => bitVal_congr _ (x + y + 1 = z + E) (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + 1 + (2 * y + 1) + 0 = 2 * z + 1 + 2 * E))) as bs ts (fun x y z => bitVal_of_not _ (by omega)), z]
    field_alg
  · unfold addF
    rw [mle3_cons, hp]
    generalize 2 ^ as.length * e = E
    rw [mle3_congr (T := fun x y z => bitVal (decide (2 * x + 2 * y + 1 = 2 * z + 2 * E))) as bs ts (fun x y z => bitVal_of_not _ (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + 2 * y + 1 = 2 * z + 1 + 2 * E))) as bs ts (fun x y z => bitVal_congr _ (x + y + 0 = z + E) (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + 1 + 2 * y + 1 = 2 * z + 2 * E))) as bs ts (fun x y z => bitVal_congr _ (x + y + 1 = z + E) (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + 1 + 2 * y + 1 = 2 * z + 1 + 2 * E))) as bs ts (fun x y z => bitVal_of_not _ (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + (2 * y + 1) + 1 = 2 * z + 2 * E))) as bs ts (fun x y z => bitVal_congr _ (x + y + 1 = z + E) (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + (2 * y + 1) + 1 = 2 * z + 1 + 2 * E))) as bs ts (fun x y z => bitVal_of_not _ (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + 1 + (2 * y + 1) + 1 = 2 * z + 2 * E))) as bs ts (fun x y z => bitVal_of_not _ (by omega)),
      mle3_congr (T := fun x y z => bitVal (decide (2 * x + 1 + (2 * y + 1) + 1 = 2 * z + 1 + 2 * E))) as bs ts (fun x y z => bitVal_congr _ (x + y + 1 = z + E) (by omega)), z]
    field_alg

theorem two_mul_eq (h2 : Char2 R) (a b q : R) (h : a = add b (mul (add one one) q)) : a = b := by
  rw [h, h2, zero_mul, add_zero]

/-- **The circuit's carry chain is the extension of the addition**, for any starting state. -/
theorem addChain_eq (h2 : Char2 R) : ∀ (as bs ts : List R), as.length = bs.length → as.length = ts.length → ∀ cl ca : R,
    addChain cl ca as bs ts = (add (mul cl (addF 0 0 as bs ts)) (mul ca (addF 1 0 as bs ts)),
      add (mul cl (addF 0 1 as bs ts)) (mul ca (addF 1 1 as bs ts)))
  | [], [], [], _, _, cl, ca => by
    have e00 : (addF 0 0 [] [] [] : R) = one := rfl
    have e10 : (addF 1 0 [] [] [] : R) = zero := rfl
    have e01 : (addF 0 1 [] [] [] : R) = zero := rfl
    have e11 : (addF 1 1 [] [] [] : R) = one := rfl
    rw [e00, e10, e01, e11]
    show (cl, ca) = _
    congr 1 <;> field_alg
  | a :: as, b :: bs, t :: ts, h, h', cl, ca => by
    have ih := addChain_eq h2 as bs ts (by simpa using h) (by simpa using h')
    unfold addChain
    simp only
    rw [ih, (addF_cons 0 a b t as bs ts).1, (addF_cons 0 a b t as bs ts).2, (addF_cons 1 a b t as bs ts).1, (addF_cons 1 a b t as bs ts).2]
    simp only [sub_char2 h2]
    have hx : add (mul a (add one b)) (mul b (add one a)) = add a b :=
      two_mul_eq h2 _ _ (mul a b) (by field_alg)
    rw [hx]
    congr 1 <;> field_alg

/-- Arithmetic shifts use the final carry, the extension of `[a + b ≥ 2^n]`, the state the carry in. -/
def carryChain {R : Type} [CommRingOps R] : R → List R → List R → R
  | c, a :: as, b :: bs => carryChain (add (mul a b) (mul c (add a b))) as bs
  | c, _, _ => c

def geF (c : Nat) (as bs : List R) : R :=
  mle (fun b => mle (fun a => bitVal (decide (2 ^ as.length ≤ a + b + c))) as) bs

theorem geF_cons (a b : R) (as bs : List R) :
    geF 0 (a :: as) (b :: bs) = add (mul (sub one (mul a b)) (geF 0 as bs)) (mul (mul a b) (geF 1 as bs))
      ∧ geF 1 (a :: as) (b :: bs) = add (mul (mul (sub one a) (sub one b)) (geF 0 as bs))
          (mul (sub one (mul (sub one a) (sub one b))) (geF 1 as bs)) := by
  have hp : 2 ^ (a :: as).length = 2 * 2 ^ as.length := Nat.pow_succ'
  have key : ∀ (c i j d : Nat), i + j + c = 2 * d ∨ i + j + c = 2 * d + 1 →
      mle (fun y => mle (fun x => (bitVal (decide (2 * 2 ^ as.length ≤ 2 * x + i + (2 * y + j) + c)) : R)) as) bs = geF d as bs := by
    intro c i j d h
    unfold geF
    congr 1; funext y; congr 1; funext x
    exact bitVal_congr _ _ (by omega)
  constructor
  · unfold geF
    rw [hp]
    simp only [mle_cons_split, mle_add, mle_scale]
    have k00 := key 0 0 0 0 (by omega)
    have k10 := key 0 1 0 0 (by omega)
    have k01 := key 0 0 1 0 (by omega)
    have k11 := key 0 1 1 1 (by omega)
    simp only [Nat.add_zero] at k00 k10 k01 k11 ⊢
    rw [k00, k10, k01, k11]
    show _ = add (mul _ (geF 0 as bs)) (mul _ (geF 1 as bs))
    field_alg
  · unfold geF
    rw [hp]
    simp only [mle_cons_split, mle_add, mle_scale]
    have k00 := key 1 0 0 0 (by omega)
    have k10 := key 1 1 0 1 (by omega)
    have k01 := key 1 0 1 1 (by omega)
    have k11 := key 1 1 1 1 (by omega)
    simp only [Nat.add_zero] at k00 k10 k01 k11 ⊢
    rw [k00, k10, k01, k11]
    show _ = add (mul _ (geF 0 as bs)) (mul _ (geF 1 as bs))
    field_alg

theorem carryChain_eq (h2 : Char2 R) : ∀ (as bs : List R), as.length = bs.length → ∀ c : R,
    carryChain c as bs = add (mul (sub one c) (geF 0 as bs)) (mul c (geF 1 as bs))
  | [], [], _, c => by
    have e0 : (geF 0 [] [] : R) = zero := rfl
    have e1 : (geF 1 [] [] : R) = one := rfl
    rw [e0, e1]; show c = _; field_alg
  | a :: as, b :: bs, h, c => by
    show carryChain _ as bs = _
    rw [carryChain_eq h2 as bs (by simpa using h), (geF_cons a b as bs).1, (geF_cons a b as bs).2]
    simp only [sub_char2 h2]
    refine two_mul_eq h2 _ _ (neg (mul (mul c (add one (mul a b))) (add (geF 0 as bs) (geF 1 as bs)))) ?_
    field_alg

end ClosedForms

section Ext
variable {R : Type} [LawfulCommRing R]

/-- `R~(o, u, h)`: the extension of a routing table with `p` source variables, at the output point `o`
and the routing point `u ++ h`. -/
def tableExt (Rt : Nat → Nat → Nat → Bool) (p : Nat) (ro uh : List R) : R :=
  mle (fun k => mle (fun o => bitVal (Rt o (k % 2 ^ p) (k / 2 ^ p))) ro) uh

theorem tableExt_split (Rt : Nat → Nat → Nat → Bool) (ro us hs : List R) :
    tableExt Rt us.length ro (us ++ hs) = mle (fun h => mle (fun u => mle (fun o => bitVal (Rt o u h)) ro) us) hs := by
  unfold tableExt
  rw [mle_append]
  congr 1; funext h
  refine mle_congr _ (fun u hu => ?_)
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hu, Nat.zero_add]

theorem foldl_mul_eqTab : ∀ (xs : List R) (c : R), xs.foldl mul c = mul c (eqTab xs (2 ^ xs.length - 1))
  | [], c => (mul_one c).symm
  | x :: xs, c => by
    have hp : 2 ^ (x :: xs).length = 2 * 2 ^ xs.length := Nat.pow_succ'
    have hpos := Nat.two_pow_pos xs.length
    show xs.foldl mul (mul c x) = mul c (mul (if (2 ^ (x :: xs).length - 1) % 2 = 1 then x else sub one x) (eqTab xs ((2 ^ (x :: xs).length - 1) / 2)))
    rw [foldl_mul_eqTab xs, ite_eq_left (by omega), show (2 ^ (x :: xs).length - 1) / 2 = 2 ^ xs.length - 1 by omega, mul_assoc]

theorem sumTo_four_ring (f : Nat → R) : sumTo f 4 = add (add (add (f 0) (f 1)) (f 2)) (f 3) := by
  show add (add (add (add zero (f 0)) (f 1)) (f 2)) (f 3) = _
  rw [zero_add]

/-- One carry circuit for shifts of either width. The final two coordinates choose the kind. -/
def shiftBy {R : Type} [CommRingOps R] (indicator : List R → Nat → R) (n : Nat) (o u h : List R) : R :=
  let amount := h.take n
  let kind := indicator (h.drop n)
  let left := addChain one zero u amount o
  add (add (mul (add (kind 0) (kind 3)) left.1) (mul (kind 3) left.2))
    (add (mul (add (kind 1) (kind 2)) (addChain one zero o amount u).1)
      (mul (kind 2) (mul (carryChain zero o amount) (u.foldl mul one))))

def shiftEval (o u h : List R) : R := shiftBy eqTab 6 o u h

/-- The low word discards any upper input and has a zero upper output. -/
def shiftLow {R : Type} [CommRingOps R] (indicator : List R → Nat → R) (o u h : List R) : R :=
  mul (sub one (o.getD 5 zero)) (mul (sub one (u.getD 5 zero)) (shiftBy indicator 5 (o.take 5) (u.take 5) h))

def shiftWordR (W o u h : Nat) : Bool :=
  if h / W = 0 then decide (o = u + h % W)
  else if h / W = 1 then decide (u = o + h % W)
  else if h / W = 2 then decide (u = min (o + h % W) (W - 1))
  else decide (o = (u + h % W) % W)

theorem addChain_start (h2 : Char2 R) (as bs ts : List R) (h : as.length = bs.length) (h' : as.length = ts.length) :
    addChain one zero as bs ts = (addF 0 0 as bs ts, addF 0 1 as bs ts) := by
  rw [addChain_eq h2 as bs ts h h']
  congr 1 <;> field_alg

/-- **The verifier's evaluation of a shift's table is its extension**, at every point. -/
theorem shiftBy_eq (h2 : Char2 R) (n : Nat) (hn : n = 5 ∨ n = 6) (o u h : List R) (ho : o.length = n) (hu : u.length = n) (hh : h.length = n + 2) :
    tableExt (shiftWordR (2 ^ n)) n o (u ++ h) = shiftBy eqTab n o u h := by
  have hN := Nat.two_pow_pos n
  have ham : (h.take n).length = n := by rw [List.length_take]; omega
  have hk : (h.drop n).length = 2 := by rw [List.length_drop]; omega
  have e := tableExt_split (shiftWordR (2 ^ n)) o u h
  rw [hu] at e
  rw [e, ← List.take_append_drop n h]
  unfold shiftBy
  rw [List.take_left' ham, List.drop_left' ham]
  generalize h.take n = am at ham ⊢
  generalize h.drop n = ks at hk ⊢
  rw [mle_append, ← sum_eq_mul_eq_mle, hk, ham]
  show sumTo _ 4 = _
  rw [sumTo_four_ring]
  have d : ∀ a k, a < (2 ^ n) → (a + 2 ^ n * k) / (2 ^ n) = k ∧ (a + 2 ^ n * k) % (2 ^ n) = a := by
    intro a k ha
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha, Nat.zero_add]
    exact ⟨rfl, rfl⟩
  have pt : ∀ (T T' : Nat → Nat → Nat → R), (∀ a u o, a < (2 ^ n) → u < (2 ^ n) → o < (2 ^ n) → T a u o = T' a u o) →
      mle (fun a => mle (fun u => mle (fun o => T a u o) o) u) am = mle (fun a => mle (fun u => mle (fun o => T' a u o) o) u) am :=
    fun T T' H => mle_congr _ (fun a ha => mle_congr _ (fun x hx => mle_congr _ (fun y hy => by
      rw [ham] at ha; rw [hu] at hx; rw [ho] at hy; exact H a x y ha hx hy)))
  have g0 : mle (fun a => mle (fun u => mle (fun o => (bitVal ((shiftWordR (2 ^ n)) o u (a + 2 ^ n * 0)) : R)) o) u) am = addF 0 0 u am o := by
    unfold addF mle3
    rw [hu]
    refine pt _ (fun a u o => bitVal (decide (u + a + 0 = o + 2 ^ n * 0))) (fun a u o ha _ _ => ?_)
    obtain ⟨e1, e2⟩ := d a 0 ha
    unfold shiftWordR
    rw [e1, e2, ite_eq_left rfl]
    exact bitVal_congr _ _ (by omega)
  have g1 : mle (fun a => mle (fun u => mle (fun o => (bitVal ((shiftWordR (2 ^ n)) o u (a + 2 ^ n * 1)) : R)) o) u) am = addF 0 0 o am u := by
    unfold addF mle3
    rw [ho, pt _ (fun a u o => bitVal (decide (o + a + 0 = u + 2 ^ n * 0))) (fun a u o ha _ _ => by
      obtain ⟨e1, e2⟩ := d a 1 ha
      unfold shiftWordR
      rw [e1, e2, ite_eq_right (by decide), ite_eq_left rfl]
      exact bitVal_congr _ _ (by omega))]
    congr 1; funext a
    exact mle_swap (fun u o => bitVal (decide (o + a + 0 = u + 2 ^ n * 0))) u o
  have g2 : mle (fun a => mle (fun u => mle (fun o => (bitVal ((shiftWordR (2 ^ n)) o u (a + 2 ^ n * 2)) : R)) o) u) am
      = add (addF 0 0 o am u) (mul (geF 0 o am) (eqTab u (2 ^ n - 1))) := by
    rw [pt _ (fun a u o => add (bitVal (decide (o + a + 0 = u + 2 ^ n * 0)))
      (mul (bitVal (decide (2 ^ n ≤ o + a + 0))) (bitVal (decide (u = (2 ^ n - 1)))))) (fun a u o ha hu ho => by
        obtain ⟨e1, e2⟩ := d a 2 ha
        unfold shiftWordR
        rw [e1, e2, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, bitVal_mul]
        by_cases h : (2 ^ n) ≤ o + a
        · rw [bitVal_of_not (o + a + 0 = u + 2 ^ n * 0) (by omega), zero_add, decide_eq_true (p := 2 ^ n ≤ o + a + 0) (by omega), Bool.true_and]
          exact bitVal_congr _ _ (by omega)
        · rw [decide_eq_false (p := 2 ^ n ≤ o + a + 0) (by omega), Bool.false_and]
          show _ = add _ zero
          rw [add_zero]
          exact bitVal_congr _ _ (by omega))]
    simp only [mle_add, mle_scale_right]
    congr 1
    · unfold addF mle3
      rw [ho]
      congr 1; funext a
      exact mle_swap (fun u o => bitVal (decide (o + a + 0 = u + 2 ^ n * 0))) u o
    · have hi : mle (fun u => (bitVal (decide (u = (2 ^ n - 1))) : R)) u = eqTab u (2 ^ n - 1) := mle_ind u (2 ^ n - 1) (by rw [hu]; omega)
      simp only [mle_scale, hi, mle_scale_right]
      unfold geF
      rw [ho]
  have g3 : mle (fun a => mle (fun u => mle (fun o => (bitVal ((shiftWordR (2 ^ n)) o u (a + 2 ^ n * 3)) : R)) o) u) am
      = add (addF 0 0 u am o) (addF 0 1 u am o) := by
    rw [pt _ (fun a u o => add (bitVal (decide (u + a + 0 = o + 2 ^ n * 0))) (bitVal (decide (u + a + 0 = o + 2 ^ n * 1)))) (fun a u o ha hu ho => by
        obtain ⟨e1, e2⟩ := d a 3 ha
        unfold shiftWordR
        rw [e1, e2, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        by_cases h : (2 ^ n) ≤ u + a
        · rw [bitVal_of_not (u + a + 0 = o + 2 ^ n * 0) (by omega), zero_add]
          exact bitVal_congr _ _ (by rcases hn with rfl | rfl <;> omega)
        · rw [bitVal_of_not (u + a + 0 = o + 2 ^ n * 1) (by omega), add_zero]
          exact bitVal_congr _ _ (by rcases hn with rfl | rfl <;> omega))]
    simp only [mle_add]
    unfold addF mle3
    rw [hu]
  dsimp only
  rw [g0, g1, g2, g3, addChain_start h2 u am o (by omega) (by omega), addChain_start h2 o am u (by omega) (by omega),
    carryChain_eq h2 o am (by omega), foldl_mul_eqTab, hu]
  show _ = add (add _ (mul _ (addF 0 1 u am o))) (add _ (mul _ (mul _ (mul one (eqTab u (2 ^ n - 1))))))
  field_alg

theorem shiftEval_eq (h2 : Char2 R) (o u h : List R) (ho : o.length = 6) (hu : u.length = 6) (hh : h.length = 8) :
    tableExt shiftR 6 o (u ++ h) = shiftEval o u h :=
  shiftBy_eq h2 6 (.inr rfl) o u h ho hu hh

/-- An omitted high bit can only be zero: its contribution is the factor `1 - x`. -/
theorem mle_low_word (f : Nat → R) (xs : List R) (hx : xs.length = 6)
    (hz : ∀ i, 32 ≤ i → i < 64 → f i = zero) :
    mle f xs = mul (sub one (xs.getD 5 zero)) (mle f (xs.take 5)) := by
  have split : xs = xs.take 5 ++ [xs.getD 5 zero] := by
    match xs, hx with
    | [_, _, _, _, _, _], _ => rfl
  have hl : (xs.take 5).length = 5 := by rw [List.length_take]; omega
  conv => lhs; rw [split, mle_append, hl, mle_cons_split]
  change add (mul _ (mle (fun i => f (i + 2 ^ 5 * 0)) (xs.take 5)))
    (mul _ (mle (fun i => f (i + 2 ^ 5 * 1)) (xs.take 5))) = _
  rw [mle_congr (v := fun i => f (i + 2 ^ 5 * 1)) (w := fun _ => zero) _ (fun i hi => by
      rw [hl] at hi; exact hz _ (by omega) (by omega)), mle_const, mul_zero, add_zero]
  rfl

theorem shiftLow_eq (h2 : Char2 R) (o u h : List R) (ho : o.length = 6) (hu : u.length = 6) (hh : h.length = 7) :
    tableExt shiftR32 6 o (u ++ h) = shiftLow eqTab o u h := by
  have lo : (o.take 5).length = 5 := by rw [List.length_take]; omega
  have lu : (u.take 5).length = 5 := by rw [List.length_take]; omega
  have e := tableExt_split shiftR32 o u h
  rw [hu] at e
  have e' := tableExt_split (shiftWordR (2 ^ 5)) (o.take 5) (u.take 5) h
  rw [lu] at e'
  unfold shiftLow
  rw [e, ← shiftBy_eq h2 5 (.inl rfl) _ _ _ lo lu hh, e', ← mle_scale, ← mle_scale]
  refine mle_congr _ (fun k _ => ?_)
  have eo : ∀ x, mle (fun y => (bitVal (shiftR32 y x k) : R)) o =
      mul (sub one (o.getD 5 zero)) (mle (fun y => bitVal (shiftR32 y x k)) (o.take 5)) :=
    fun x => mle_low_word _ o ho (fun y hy _ => by simp [shiftR32, hy, bitVal])
  simp only [eo, mle_scale]
  congr 1
  rw [mle_low_word _ u hu]
  · congr 1
    refine mle_congr _ (fun x hx => mle_congr _ (fun y hy => ?_))
    rw [lu] at hx; rw [lo] at hy
    unfold shiftR32 shiftWordR
    rw [ite_eq_right (by omega)]
    change bitVal (if k / 32 = 0 then _ else _) = bitVal (if k / 32 = 0 then _ else _)
    split <;> simp only [*, and_true, show x < 32 by omega]
    split <;> try rfl
    split <;> try rfl
    exact bitVal_congr _ _ (by omega)
  · intro x hx _
    rw [mle_congr (w := fun _ => zero) _ (fun y hy => ?_), mle_const]
    rw [lo] at hy
    show bitVal _ = zero
    have hbad : shiftR32 y x k = false := by
      unfold shiftR32
      repeat' first | split | rfl | apply decide_eq_false <;> omega
    rw [hbad]; rfl

end Ext

section StoreExt
variable {R : Type} [LawfulCommRing R]

theorem eqTab_append : ∀ (xs ys : List R) (k : Nat),
    eqTab (xs ++ ys) k = mul (eqTab xs (k % 2 ^ xs.length)) (eqTab ys (k / 2 ^ xs.length))
  | [], ys, k => by
    show eqTab ys k = mul one (eqTab ys (k / 1))
    rw [one_mul, Nat.div_one]
  | x :: xs, ys, k => by
    have hp : 2 ^ (x :: xs).length = 2 * 2 ^ xs.length := Nat.pow_succ'
    show mul (if k % 2 = 1 then x else sub one x) (eqTab (xs ++ ys) (k / 2))
      = mul (mul (if k % 2 ^ (x :: xs).length % 2 = 1 then x else sub one x) (eqTab xs (k % 2 ^ (x :: xs).length / 2))) _
    rw [eqTab_append xs ys, hp, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, mul_assoc]

/-- `Routing::eval` for a store: the 85 triples of a width, an offset and a byte of the store. -/
def storeBy {R : Type} [CommRingOps R] (eqTab : List R → Nat → R) (eqPoints : List R → List R → R)
    (sumTo : (Nat → R) → Nat → R) (o u h : List R) : R :=
  let to := eqTab (o.drop 3)
  let frm := eqTab ((u.drop 3).take 3)
  let source := u.getD 6 zero
  mul (eqPoints (o.take 3) (u.take 3))
    (sumTo (fun log => mul (eqTab (h.take 2) log) (sumTo (fun a => mul (eqTab (h.drop 2) a)
      (sumTo (fun i => if a + i < 8 then mul (to (a + i)) (add (frm (a + i)) (mul source (add (frm (a + i)) (frm i)))) else zero)
        (2 ^ log))) 8)) 4)

def storeEval (o u h : List R) : R := storeBy eqTab eqPoints sumTo o u h

/-- The store's table, byte by byte. -/
theorem storeR_bytes (log a ol ob ul uh : Nat) (hl : log < 4) (hol : ol < 8) (hob : ob < 8) (hul : ul < 8) :
    (bitVal (storeR (ol + 8 * ob) (ul + 8 * uh) (log + 4 * a)) : R)
      = mul (bitVal (decide (ol = ul))) (sumTo (fun i => if a + i < 8 then
          mul (bitVal (decide (ob = a + i))) (add (bitVal (decide (uh = a + i))) (bitVal (decide (uh = 8 + i)))) else zero) (2 ^ log)) := by
  have e1 : (log + 4 * a) / 4 = a := by omega
  have e2 : (log + 4 * a) % 4 = log := by omega
  have e3 : (ol + 8 * ob) / 8 = ob := by omega
  unfold storeR inStore
  rw [e1, e2, e3]
  by_cases h : a ≤ ob ∧ ob < a + 2 ^ log
  · rw [decide_eq_true h, Bool.true_and, sumTo_single _ (ob - a) (fun i hi => by
      by_cases h8 : a + i < 8
      · rw [ite_eq_left h8, bitVal_of_not (ob = a + i) (by omega), zero_mul]
      · rw [ite_eq_right h8]) _ (by omega), ite_eq_left (by omega),
      show a + (ob - a) = ob by omega, decide_eq_true (rfl : ob = ob)]
    show _ = mul _ (mul one _)
    rw [one_mul]
    by_cases hlo : ol = ul
    · subst hlo
      rw [decide_eq_true (rfl : ol = ol)]
      show _ = mul one _
      rw [one_mul, decide_eq_decide.mpr (show ol + 8 * uh = ol + 8 * ob ↔ uh = ob by omega),
        decide_eq_decide.mpr (show ol + 8 * uh = 64 + (ol + 8 * ob - 8 * a) ↔ uh = 8 + (ob - a) by omega)]
      by_cases h1 : uh = ob
      · rw [decide_eq_true h1, bitVal_of_not (uh = 8 + (ob - a)) (by omega), add_zero, Bool.true_or]
      · rw [decide_eq_false h1, Bool.false_or]
        show _ = add zero _
        rw [zero_add]
    · rw [bitVal_of_not (ol = ul) hlo, zero_mul, decide_eq_false (p := ul + 8 * uh = ol + 8 * ob) (by omega),
        decide_eq_false (p := ul + 8 * uh = 64 + (ol + 8 * ob - 8 * a)) (by omega)]
      rfl
  · rw [decide_eq_false h, Bool.false_and, sumTo_eq_zero _ (fun i hi => by
      by_cases h8 : a + i < 8
      · rw [ite_eq_left h8, bitVal_of_not (ob = a + i) (by omega), zero_mul]
      · rw [ite_eq_right h8]), LawfulCommRing.mul_zero]
    rfl

/-- One width and offset of a store. -/
theorem store_at (o3 ob u3 ut : List R) (h1 : o3.length = 3) (h2 : ob.length = 3) (h3 : u3.length = 3) (h4 : ut.length = 4)
    (log a : Nat) (hl : log < 4) :
    mle (fun u => mle (fun o => (bitVal (storeR o u (log + 4 * a)) : R)) (o3 ++ ob)) (u3 ++ ut)
      = mul (eqPoints o3 u3) (sumTo (fun i => if a + i < 8 then
          mul (eqTab ob (a + i)) (add (eqTab ut (a + i)) (eqTab ut (8 + i))) else zero) (2 ^ log)) := by
  have hlog : 2 ^ log ≤ 8 := Nat.pow_le_pow_right (n := 2) (by decide) (show log ≤ 3 by omega)
  rw [mle_append]
  have hin : ∀ uh, mle (fun ul => mle (fun o => (bitVal (storeR o (ul + 2 ^ u3.length * uh) (log + 4 * a)) : R)) (o3 ++ ob)) u3
      = mul (eqPoints o3 u3) (sumTo (fun i => if a + i < 8 then
          mul (eqTab ob (a + i)) (add (bitVal (decide (uh = a + i))) (bitVal (decide (uh = 8 + i)))) else zero) (2 ^ log)) := by
    intro uh
    rw [mle_congr (w := fun ul => mul (eqTab o3 ul) (sumTo (fun i => if a + i < 8 then
          mul (eqTab ob (a + i)) (add (bitVal (decide (uh = a + i))) (bitVal (decide (uh = 8 + i)))) else zero) (2 ^ log))) u3 (fun ul hul => ?_),
      mle_scale_right, mle_eqTab o3 u3 (by omega)]
    rw [h3] at hul ⊢
    rw [mle_append, mle_congr (w := fun obv => mul (eqTab o3 ul) (sumTo (fun i => if a + i < 8 then
          mul (bitVal (decide (obv = a + i))) (add (bitVal (decide (uh = a + i))) (bitVal (decide (uh = 8 + i)))) else zero) (2 ^ log))) ob (fun obv hob => ?_),
      mle_scale, mle_sumTo]
    · congr 1
      refine sumTo_congr _ (fun i hi => ?_)
      by_cases h8 : a + i < 8
      · simp only [h8, ite_true]
        rw [mle_scale_right, mle_ind ob (a + i) (by rw [h2]; exact h8)]
      · simp only [h8, ite_false]; exact mle_const _ _
    · rw [h2] at hob
      rw [mle_congr (w := fun olv => mul (bitVal (decide (olv = ul))) (sumTo (fun i => if a + i < 8 then
          mul (bitVal (decide (obv = a + i))) (add (bitVal (decide (uh = a + i))) (bitVal (decide (uh = 8 + i)))) else zero) (2 ^ log))) o3 (fun olv hol => by
            rw [h1] at hol ⊢; exact storeR_bytes log a olv obv ul uh hl hol hob hul),
        mle_scale_right, mle_ind o3 ul (by rw [h1]; exact hul)]
  simp only [hin, mle_scale, mle_sumTo]
  congr 1
  refine sumTo_congr _ (fun i hi => ?_)
  by_cases h8 : a + i < 8
  · simp only [h8, ite_true]
    rw [mle_scale, mle_add, mle_ind ut (a + i) (by rw [h4]; omega), mle_ind ut (8 + i) (by rw [h4]; omega)]
  · simp only [h8, ite_false]; exact mle_const _ _

/-- **The verifier's evaluation of the store table is its extension**, at every point. -/
theorem storeEval_eq (h2 : Char2 R) (o u h : List R) (ho : o.length = 6) (hu : u.length = 7) (hh : h.length = 5) :
    tableExt storeR 7 o (u ++ h) = storeEval o u h := by
  have e := tableExt_split storeR o u h
  rw [hu] at e
  have l1 : (o.take 3).length = 3 := by rw [List.length_take]; omega
  have l2 : (o.drop 3).length = 3 := by rw [List.length_drop]; omega
  have l3 : (u.take 3).length = 3 := by rw [List.length_take]; omega
  have l4 : (u.drop 3).length = 4 := by rw [List.length_drop]; omega
  have l5 : (h.take 2).length = 2 := by rw [List.length_take]; omega
  have l6 : (h.drop 2).length = 3 := by rw [List.length_drop]; omega
  have hsplit : u.drop 3 = (u.drop 3).take 3 ++ [u.getD 6 zero] := by
    match u, hu with
    | [a, b, c, d, e, f, g], _ => rfl
  have l7 : ((u.drop 3).take 3).length = 3 := by rw [List.length_take]; omega
  have G := store_at (o.take 3) (o.drop 3) (u.take 3) (u.drop 3) l1 l2 l3 l4
  rw [List.take_append_drop, List.take_append_drop] at G
  have eh : mle (fun h => mle (fun u => mle (fun o => (bitVal (storeR o u h) : R)) o) u) h
      = mle (fun a => mle (fun log => mle (fun u => mle (fun o => (bitVal (storeR o u (log + 4 * a)) : R)) o) u) (h.take 2)) (h.drop 2) := by
    conv => lhs; rw [← List.take_append_drop 2 h, mle_append, l5]
  rw [e, eh, ← mle_swap (fun log a => mle (fun u => mle (fun o => (bitVal (storeR o u (log + 4 * a)) : R)) o) u)]
  unfold storeEval storeBy
  rw [← sum_eq_mul_eq_mle, l5, ← sumTo_scale]
  refine sumTo_congr _ (fun log hlog => ?_)
  rw [← sum_eq_mul_eq_mle, l6]
  have hlog8 : 2 ^ log ≤ 8 := Nat.pow_le_pow_right (n := 2) (by decide) (show log ≤ 3 by omega)
  rw [← mul_assoc, mul_comm (eqPoints _ _), mul_assoc, ← sumTo_scale (eqPoints _ _)]
  congr 1
  refine sumTo_congr _ (fun a _ => ?_)
  rw [G log a hlog, ← mul_assoc, mul_comm (eqTab _ a), mul_assoc]
  congr 2
  refine sumTo_congr _ (fun i hi => ?_)
  by_cases h8 : a + i < 8
  · simp only [h8, ite_true]
    congr 1
    rw [hsplit, eqTab_append, eqTab_append, ← hsplit, l7, Nat.mod_eq_of_lt h8, Nat.div_eq_of_lt h8,
      show (8 + i) % 2 ^ 3 = i by omega, show (8 + i) / 2 ^ 3 = 1 by omega]
    show add (mul _ (mul (sub one _) one)) (mul _ (mul _ one)) = _
    exact two_mul_eq h2 _ _ (neg (mul (u.getD 6 zero) (eqTab ((u.drop 3).take 3) (a + i)))) (by rw [ite_eq_left (by decide)]; field_alg)
  · simp only [h8, ite_false]

end StoreExt

/-! ## 6. The lane and the statement -/

/-- One digit of the routing index: `2^vars` indicator bits of the lane from `pos`, or the bit `pos`. -/
inductive Selector where
  | oneHot (pos vars : Nat)
  | bit (pos : Nat)

def Selector.vars : Selector → Nat
  | .oneHot _ v => v
  | .bit _ => 1

/-- The indicator the lane `b` holds for the digit's value `u`. -/
def Selector.ind (b : Nat → Bool) : Selector → Nat → Bool
  | .oneHot p _, u => b (p + u)
  | .bit p, u => if u % 2 = 1 then b p else !b p

/-- No two bits of the field are set. -/
def Selector.AtMostOne (b : Nat → Bool) : Selector → Prop
  | .oneHot p v => ∀ k k', k < 2 ^ v → k' < 2 ^ v → b (p + k) = true → b (p + k') = true → k = k'
  | .bit _ => True

def varsOf : List Selector → Nat
  | [] => 0
  | d :: ds => d.vars + varsOf ds

/-- `Q(h)`: every digit's indicator is set. -/
def selected (b : Nat → Bool) : List Selector → Nat → Bool
  | [], _ => true
  | d :: ds, h => d.ind b (h % 2 ^ d.vars) && selected b ds (h / 2 ^ d.vars)

inductive Routing where
  | shift64 | store64 | shift32

def Routing.sourceVars : Routing → Nat
  | .shift64 => 0
  | .store64 => 1
  | .shift32 => 0

def Routing.indexVars : Routing → Nat
  | .shift64 => 8
  | .store64 => 5
  | .shift32 => 7

def Routing.table : Routing → Nat → Nat → Nat → Bool
  | .shift64 => shiftR
  | .store64 => storeR
  | .shift32 => shiftR32

/-- Lanes of `2^posVars` bits; the output and the sources are 64-bit words of the lane. -/
structure Router where
  routing : Routing
  posVars : Nat
  output : Nat
  sources : List Nat
  selectors : List Selector

namespace Router

variable (C : Router)

/-- Lane `j` of the committed table. -/
def lane (B : Nat → Bool) (j : Nat) : Nat → Bool := fun p => B (p + 2 ^ C.posVars * j)

def outBit (b : Nat → Bool) (o : Nat) : Bool := b (64 * C.output + o)

/-- Source bit `u`: bit `u % 64` of source word `u / 64`. -/
def srcBit (b : Nat → Bool) (u : Nat) : Bool := b (64 * C.sources.getD (u / 64) 0 + u % 64)

/-- **What the router states about a lane**: each one-hot field has at most one bit set, and the output
word is the routing of the sources by the selector. -/
def LaneOk (R : Type) [LawfulCommRing R] (b : Nat → Bool) : Prop :=
  (∀ d, d ∈ C.selectors → d.AtMostOne b) ∧
    ∀ o, o < 64 → (bitVal (C.outBit b o) : R)
      = routed C.routing.table (2 ^ (6 + C.routing.sourceVars)) (2 ^ C.routing.indexVars) (C.srcBit b)
          (fun h => bitVal (selected b C.selectors h)) o

/-- `BinaryRouterCo::fits`. -/
structure Fits : Prop where
  output : 64 * (C.output + 1) ≤ 2 ^ C.posVars
  sources : ∀ s, s < 2 ^ C.routing.sourceVars → 64 * (C.sources.getD s 0 + 1) ≤ 2 ^ C.posVars
  digits : varsOf C.selectors = C.routing.indexVars
  oneHot : ∀ p v, Selector.oneHot p v ∈ C.selectors → p % 2 ^ v = 0 ∧ p + 2 ^ v ≤ 2 ^ C.posVars
  bit : ∀ p, Selector.bit p ∈ C.selectors → p < 2 ^ C.posVars

end Router

/-! ## 7. The verifier -/

section Verifier

variable {R : Type} [LawfulField R]

/-- The factor of a digit from the sent value: a bit's two indicators extend to `q + 1 + r`. -/
def digitFactor : Selector → List R → R → R
  | .oneHot _ _, _, q => q
  | .bit _, r, q => add q (add one (r.getD 0 zero))

/-- `Π_i q_i`, the digit points cut from `h`, low digit first. -/
def prodFactors : List Selector → List R → (Nat → R) → R
  | [], _, _ => one
  | d :: ds, h, q => mul (digitFactor d (h.take d.vars) (q 0)) (prodFactors ds (h.drop d.vars) (fun i => q (i + 1)))

/-- `q_i^3 + C(r_i) q_i'` for each one-hot field. -/
def collisions : List Selector → List R → (Nat → R) → (Nat → R) → List R
  | [], _, _, _ => []
  | .oneHot _ v :: ds, h, q, q' => add (cube (q 0)) (mul (cycProd (h.take v)) (q' 0))
      :: collisions ds (h.drop v) (fun i => q (i + 1)) (fun i => q' (i + 1))
  | .bit _ :: ds, h, q, q' => collisions ds (h.drop 1) (fun i => q (i + 1)) (fun i => q' (i + 1))

def oneHots : List Selector → Nat
  | [] => 0
  | .oneHot _ _ :: ds => oneHots ds + 1
  | .bit _ :: ds => oneHots ds

/-- No coordinate of a one-hot field's point is a root of `1 + x + x^2`. -/
def DigitsRegular : List Selector → List R → Prop
  | [], _ => True
  | .oneHot _ v :: ds, h => Regular (h.take v) ∧ DigitsRegular ds (h.drop v)
  | .bit _ :: ds, h => DigitsRegular ds (h.drop 1)

/-- The committed table's extension. -/
def tableAt (B : Nat → Bool) (pt : List R) : R := mle (fun x => bitVal (B x)) pt

/-- `LaneHost::lift`: the field's variables, the bits of its position, the lane. -/
def liftPt (posVars pos : Nat) (low z : List R) : List R :=
  low ++ bitsPt (pos / 2 ^ low.length) (posVars - low.length) ++ z

/-- The selectors' values are the table's: a one-hot field at its digit's point and at the second point,
a bit as it is. -/
def SelClaims (B : Nat → Bool) (posVars : Nat) (z : List R) : List Selector → List R → (Nat → R) → (Nat → R) → Prop
  | [], _, _, _ => True
  | .oneHot p v :: ds, h, q, q' => q 0 = tableAt B (liftPt posVars p (h.take v) z)
      ∧ q' 0 = tableAt B (liftPt posVars p ((h.take v).map rPrime) z)
      ∧ SelClaims B posVars z ds (h.drop v) (fun i => q (i + 1)) (fun i => q' (i + 1))
  | .bit p :: ds, h, q, q' => q 0 = tableAt B (liftPt posVars p [] z)
      ∧ SelClaims B posVars z ds (h.drop 1) (fun i => q (i + 1)) (fun i => q' (i + 1))

end Verifier

/-! ## 8. The lane tables -/

section Tables

variable {R : Type} [LawfulField R]

theorem tableAt_lift (B : Nat → Bool) (posVars pos : Nat) (low z : List R)
    (hal : pos % 2 ^ low.length = 0) (hin : pos + 2 ^ low.length ≤ 2 ^ posVars) :
    tableAt B (liftPt posVars pos low z)
      = mle (fun j => mle (fun u => bitVal (B (pos + u + 2 ^ posVars * j))) low) z := by
  have hle : low.length ≤ posVars := by
    apply Classical.byContradiction
    intro h
    have := Nat.pow_lt_pow_right (a := 2) (by decide) (Nat.lt_of_not_le h)
    omega
  have hp : 2 ^ low.length * 2 ^ (posVars - low.length) = 2 ^ posVars := by rw [← Nat.pow_add]; congr 1; omega
  have hd : 2 ^ low.length * (pos / 2 ^ low.length) = pos := by
    have := Nat.div_add_mod pos (2 ^ low.length); omega
  have hpos := Nat.two_pow_pos low.length
  have hlt : pos / 2 ^ low.length < 2 ^ (posVars - low.length) := by
    apply Nat.div_lt_of_lt_mul; rw [hp]; omega
  unfold tableAt liftPt
  rw [mle_bitsPt_mid _ _ _ _ _ hlt]
  congr 1; funext j; congr 1; funext u
  rw [Nat.mul_add, hd, ← Nat.mul_assoc, hp]
  congr 2; omega

/-- A digit's indicators at its point, in lane `b`. -/
def digAt (b : Nat → Bool) (d : Selector) (r : List R) : R := mle (fun u => bitVal (d.ind b u)) r

/-- A one-hot field at its second point. -/
def dig2At (b : Nat → Bool) (p : Nat) (r : List R) : R := mle (fun u => bitVal (b (p + u))) (r.map rPrime)

/-- `Π_i` over the digits of a value for each digit's table of lanes. -/
def prodPhi (b : Nat → Nat → Bool) (φ : (Nat → R) → R) : List Selector → List R → R
  | [], _ => one
  | d :: ds, h => mul (φ (fun j => digAt (b j) d (h.take d.vars))) (prodPhi b φ ds (h.drop d.vars))

def collPhi (b : Nat → Nat → Bool) (φ : (Nat → R) → R) : List Selector → List R → List R
  | [], _ => []
  | .oneHot p v :: ds, h => add (cube (φ (fun j => digAt (b j) (.oneHot p v) (h.take v))))
        (mul (cycProd (h.take v)) (φ (fun j => dig2At (b j) p (h.take v)))) :: collPhi b φ ds (h.drop v)
  | .bit _ :: ds, h => collPhi b φ ds (h.drop 1)

theorem collPhi_length (b : Nat → Nat → Bool) (φ : (Nat → R) → R) : ∀ (ds : List Selector) (h : List R),
    (collPhi b φ ds h).length = oneHots ds
  | [], _ => rfl
  | .oneHot _ _ :: ds, _ => congrArg (· + 1) (collPhi_length b φ ds _)
  | .bit _ :: ds, _ => collPhi_length b φ ds _

/-- `Q~(r_h)` of a lane is the product of its digits' extensions. -/
theorem mle_selected (b : Nat → Bool) : ∀ (ds : List Selector) (h : List R), h.length = varsOf ds →
    mle (fun k => (bitVal (selected b ds k) : R)) h = prodPhi (fun _ => b) (fun f => f 0) ds h
  | [], h, _ => mle_const one h
  | d :: ds, h, hl => by
    have hl' : h.length = d.vars + varsOf ds := hl
    have h1 : (h.take d.vars).length = d.vars := by rw [List.length_take]; omega
    have h2 : (h.drop d.vars).length = varsOf ds := by rw [List.length_drop]; omega
    have hs := mle_mul_split (h.take d.vars) (h.drop d.vars) (fun u => (bitVal (d.ind b u) : R)) (fun k => bitVal (selected b ds k))
    rw [List.take_append_drop, h1, mle_selected b ds _ h2] at hs
    show _ = mul _ _
    rw [show mul (digAt b d (h.take d.vars)) (prodPhi (fun _ => b) (fun f => f 0) ds (h.drop d.vars)) = _ from hs.symm]
    congr 1; funext k
    rw [bitVal_mul]; rfl

theorem prodPhi_at (b : Nat → Nat → Bool) (j : Nat) : ∀ (ds : List Selector) (h : List R),
    prodPhi b (fun f => f j) ds h = prodPhi (fun _ => b j) (fun f => f 0) ds h
  | [], _ => rfl
  | _ :: ds, _ => congrArg (mul _) (prodPhi_at b j ds _)

/-! The lane summand as sum-check terms. -/

def digFactors (b : Nat → Nat → Bool) : List Selector → List R → List (Factor R)
  | [], _ => []
  | d :: ds, h => Factor.full (fun j => digAt (b j) d (h.take d.vars)) :: digFactors b ds (h.drop d.vars)

def collTerms (b : Nat → Nat → Bool) (eqT : Nat → R) : List Selector → List R → List R → List (Term R)
  | .oneHot p v :: ds, h, g :: gs =>
      (g, [Factor.full eqT, Factor.full (fun j => digAt (b j) (.oneHot p v) (h.take v)),
        Factor.full (fun j => digAt (b j) (.oneHot p v) (h.take v)), Factor.full (fun j => digAt (b j) (.oneHot p v) (h.take v))])
      :: (mul g (cycProd (h.take v)), [Factor.full eqT, Factor.full (fun j => dig2At (b j) p (h.take v))])
      :: collTerms b eqT ds (h.drop v) gs
  | .bit _ :: ds, h, gs => collTerms b eqT ds (h.drop 1) gs
  | _, _, _ => []

def laneTerms (b : Nat → Nat → Bool) (eqT xT : Nat → R) (ds : List Selector) (h g : List R) : List (Term R) :=
  (one, Factor.full eqT :: Factor.full xT :: digFactors b ds h) :: collTerms b eqT ds h g

theorem prodWith_dig (b : Nat → Nat → Bool) (φ : (Nat → R) → R) : ∀ (ds : List Selector) (h : List R),
    prodWith (fun f => φ f.tab) (digFactors b ds h) = prodPhi b φ ds h
  | [], _ => rfl
  | _ :: ds, _ => congrArg (mul _) (prodWith_dig b φ ds _)

theorem linComb_add : ∀ (as gs : List R) (a c : R), linComb (add a c) as gs = add a (linComb c as gs)
  | [], _, a, c => rfl
  | _ :: _, [], a, c => rfl
  | x :: as, g :: gs, a, c => by
    show linComb (add (add a c) (mul g x)) as gs = add a (linComb (add c (mul g x)) as gs)
    rw [add_assoc, linComb_add as gs]

theorem evalWith_coll (b : Nat → Nat → Bool) (φ : (Nat → R) → R) (eqT : Nat → R) : ∀ (ds : List Selector) (h g : List R),
    evalWith (fun f => φ f.tab) (collTerms b eqT ds h g) = mul (φ eqT) (linComb zero (collPhi b φ ds h) g)
  | [], _, _ => (LawfulCommRing.mul_zero _).symm
  | .oneHot p v :: ds, h, [] => (LawfulCommRing.mul_zero _).symm
  | .bit _ :: ds, h, g => evalWith_coll b φ eqT ds _ g
  | .oneHot p v :: ds, h, g :: gs => by
    show add (mul g (mul (φ eqT) (mul _ (mul _ (mul _ one))))) (add (mul (mul g _) (mul (φ eqT) (mul _ one)))
      (evalWith (fun f => φ f.tab) (collTerms b eqT ds (h.drop v) gs))) = mul (φ eqT) (linComb (add zero (mul g _)) (collPhi b φ ds (h.drop v)) gs)
    rw [evalWith_coll b φ eqT ds, add_comm zero, linComb_add]
    unfold cube
    simp only [Factor.full]
    field_alg

/-- The summand under any valuation of its tables. -/
theorem evalWith_lane (b : Nat → Nat → Bool) (φ : (Nat → R) → R) (eqT xT : Nat → R) (ds : List Selector) (h g : List R) :
    evalWith (fun f => φ f.tab) (laneTerms b eqT xT ds h g)
      = mul (φ eqT) (linComb (mul (φ xT) (prodPhi b φ ds h)) (collPhi b φ ds h) g) := by
  show add (mul one (mul (φ eqT) (mul (φ xT) (prodWith (fun f => φ f.tab) (digFactors b ds h))))) (evalWith (fun f => φ f.tab) (collTerms b eqT ds h g)) = _
  rw [prodWith_dig, evalWith_coll, ← add_zero (mul (φ xT) (prodPhi b φ ds h)), linComb_add, add_zero]
  field_alg

theorem laneTerms_full (b : Nat → Nat → Bool) (eqT xT : Nat → R) (ds : List Selector) (h g : List R) :
    TermsValid (laneTerms b eqT xT ds h g) := by
  have hd : ∀ (ds : List Selector) (h : List R) (f), f ∈ digFactors b ds h → f.Valid := by
    intro ds
    induction ds with
    | nil => intro h f hf; simp [digFactors] at hf
    | cons d ds ih =>
      intro h f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Factor.full_valid _
      · exact ih _ f hf
  have hc : ∀ (ds : List Selector) (h g : List R), TermsValid (collTerms b eqT ds h g) := by
    intro ds
    induction ds with
    | nil => intro h g t ht; simp [collTerms] at ht
    | cons d ds ih =>
      intro h g t ht
      cases d with
      | bit p => exact ih _ _ t ht
      | oneHot p v =>
        cases g with
        | nil => simp [collTerms] at ht
        | cons g gs =>
          simp only [collTerms, List.mem_cons] at ht
          rcases ht with rfl | rfl | ht
          · intro f hf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl | rfl | rfl <;> exact Factor.full_valid _
          · intro f hf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl <;> exact Factor.full_valid _
          · exact ih _ _ t ht
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | hf
    · exact Factor.full_valid _
    · exact Factor.full_valid _
    · exact hd ds h f hf
  · exact hc ds h g t ht

/-- `lane_degree` of the Rust. -/
def laneDegree (ds : List Selector) : Nat := if oneHots ds = 0 then 2 + ds.length else max (2 + ds.length) 4

theorem laneTerms_deg (b : Nat → Nat → Bool) (eqT xT : Nat → R) (ds : List Selector) (h g : List R) :
    ∀ t, t ∈ laneTerms b eqT xT ds h g → ∀ i, termDeg t i ≤ laneDegree ds := by
  have hd : ∀ (ds : List Selector) (h : List R), (digFactors b ds h).length = ds.length := by
    intro ds
    induction ds with
    | nil => intro h; rfl
    | cons d ds ih => intro h; exact congrArg (· + 1) (ih _)
  have hc : ∀ (ds : List Selector) (h g : List R) (t), t ∈ collTerms b eqT ds h g → t.2.length ≤ 4 ∧ oneHots ds ≠ 0 := by
    intro ds
    induction ds with
    | nil => intro h g t ht; simp [collTerms] at ht
    | cons d ds ih =>
      intro h g t ht
      cases d with
      | bit p => exact ih _ _ t ht
      | oneHot p v =>
        cases g with
        | nil => simp [collTerms] at ht
        | cons g gs =>
          refine ⟨?_, Nat.succ_ne_zero _⟩
          simp only [collTerms, List.mem_cons] at ht
          rcases ht with rfl | rfl | ht
          · simp
          · simp
          · exact (ih _ _ t ht).1
  intro t ht i
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  unfold laneDegree
  rcases List.mem_cons.mp ht with rfl | ht
  · simp only [List.length_cons, hd]
    split <;> omega
  · obtain ⟨h1, h2⟩ := hc ds h g t ht
    rw [ite_eq_right h2]; omega

/-! The sent values are the tables' extensions. -/

theorem mle_digAt_bit (h2 : Char2 R) (B : Nat → Bool) (posVars p : Nat) (r z : List R) (hr : r.length = 1) (hin : p < 2 ^ posVars) :
    mle (fun j => digAt (fun x => B (x + 2 ^ posVars * j)) (.bit p) r) z
      = digitFactor (.bit p) r (tableAt B (liftPt posVars p [] z)) := by
  match r, hr with
  | [x], _ =>
    rw [tableAt_lift B posVars p [] z (Nat.mod_one _) (by show p + 2 ^ 0 ≤ _; omega)]
    have e : ∀ j, digAt (fun x => B (x + 2 ^ posVars * j)) (.bit p) [x]
        = add (mle (fun u => bitVal (B (p + u + 2 ^ posVars * j))) []) (add one x) := by
      intro j
      show add (bitVal (if (2 * 0) % 2 = 1 then _ else _)) (mul x (sub (bitVal (if (2 * 0 + 1) % 2 = 1 then _ else _)) (bitVal (if (2 * 0) % 2 = 1 then _ else _))))
        = add (bitVal (B (p + 0 + 2 ^ posVars * j))) (add one x)
      rw [Nat.add_zero, ite_eq_right (by decide), ite_eq_left (by decide)]
      show add (bitVal !(B (p + 2 ^ posVars * j))) (mul x (sub (bitVal (B (p + 2 ^ posVars * j))) (bitVal !(B (p + 2 ^ posVars * j))))) = _
      cases B (p + 2 ^ posVars * j)
      · show add one (mul x (sub zero one)) = add zero (add one x)
        exact two_mul_eq h2 _ _ (neg x) (by field_alg)
      · show add zero (mul x (sub one zero)) = add one (add one x)
        exact two_mul_eq h2 _ _ (neg one) (by field_alg)
    simp only [e, mle_add, mle_const]
    rfl

theorem sel_values (h2 : Char2 R) (B : Nat → Bool) (posVars : Nat) (z : List R) : ∀ (ds : List Selector) (h : List R) (q q' : Nat → R),
    h.length = varsOf ds →
    (∀ p v, Selector.oneHot p v ∈ ds → p % 2 ^ v = 0 ∧ p + 2 ^ v ≤ 2 ^ posVars) → (∀ p, Selector.bit p ∈ ds → p < 2 ^ posVars) →
    SelClaims B posVars z ds h q q' →
    prodFactors ds h q = prodPhi (fun j x => B (x + 2 ^ posVars * j)) (fun f => mle f z) ds h
      ∧ collisions ds h q q' = collPhi (fun j x => B (x + 2 ^ posVars * j)) (fun f => mle f z) ds h
  | [], _, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | .oneHot p v :: ds, h, q, q', hl, ho, hb, hc => by
    obtain ⟨c1, c2, c3⟩ := hc
    have hl' : h.length = v + varsOf ds := hl
    have hlen : (h.take v).length = v := by rw [List.length_take]; omega
    obtain ⟨i1, i2⟩ := sel_values h2 B posVars z ds (h.drop v) _ _ (by rw [List.length_drop]; omega)
      (fun p v hm => ho p v (List.mem_cons_of_mem _ hm)) (fun p hm => hb p (List.mem_cons_of_mem _ hm)) c3
    obtain ⟨a1, a2⟩ := ho p v List.mem_cons_self
    have e1 : q 0 = mle (fun j => digAt (fun x => B (x + 2 ^ posVars * j)) (.oneHot p v) (h.take v)) z := by
      rw [c1, tableAt_lift B posVars p _ z (by rw [hlen]; exact a1) (by rw [hlen]; exact a2)]; rfl
    have e2 : q' 0 = mle (fun j => dig2At (fun x => B (x + 2 ^ posVars * j)) p (h.take v)) z := by
      rw [c2, tableAt_lift B posVars p _ z (by rw [List.length_map, hlen]; exact a1) (by rw [List.length_map, hlen]; exact a2)]; rfl
    constructor
    · show mul (q 0) (prodFactors ds (h.drop v) _) = mul _ _
      rw [i1, e1]; rfl
    · show add (cube (q 0)) (mul _ (q' 0)) :: collisions ds (h.drop v) _ _ = _ :: _
      rw [i2, e1, e2]
  | .bit p :: ds, h, q, q', hl, ho, hb, hc => by
    obtain ⟨c1, c3⟩ := hc
    have hl' : h.length = 1 + varsOf ds := hl
    obtain ⟨i1, i2⟩ := sel_values h2 B posVars z ds (h.drop 1) _ _ (by rw [List.length_drop]; omega)
      (fun p v hm => ho p v (List.mem_cons_of_mem _ hm)) (fun p hm => hb p (List.mem_cons_of_mem _ hm)) c3
    refine ⟨?_, i2⟩
    show mul (digitFactor (.bit p) (h.take 1) (q 0)) (prodFactors ds (h.drop 1) _) = mul _ _
    rw [i1, c1, ← mle_digAt_bit h2 B posVars p (h.take 1) z (by rw [List.length_take]; omega) (hb p List.mem_cons_self)]
    rfl

end Tables

/-! ## 9. The two reductions -/

section Reductions

variable {R : Type} [LawfulField R]

/-- `Routing::eval`. -/
def Routing.eval : Routing → List R → List R → List R → R
  | .shift64 => shiftEval
  | .store64 => storeEval
  | .shift32 => shiftLow eqTab

theorem Routing.eval_eq (h2 : Char2 R) (ρ : Routing) (o u h : List R) (ho : o.length = 6) (hu : u.length = 6 + ρ.sourceVars)
    (hh : h.length = ρ.indexVars) : ρ.eval o u h = tableExt ρ.table (6 + ρ.sourceVars) o (u ++ h) := by
  cases ρ
  · exact (shiftEval_eq h2 o u h ho hu hh).symm
  · exact (storeEval_eq h2 o u h ho hu hh).symm
  · exact (shiftLow_eq h2 o u h ho hu hh).symm

variable (C : Router)

/-- `Σ_s eq(r_s, s) X_s~(r_b)`: the lane's source bits at `r_b ++ r_s`. -/
def srcAt (b : Nat → Bool) (rb rs : List R) : R :=
  sumTo (fun s => mul (eqTab rs s) (mle (fun u => bitVal (b (64 * C.sources.getD s 0 + u))) rb)) (2 ^ rs.length)

theorem mle_srcBit (b : Nat → Bool) (rb rs : List R) (hb : rb.length = 6) :
    mle (fun u => (bitVal (C.srcBit b u) : R)) (rb ++ rs) = srcAt C b rb rs := by
  rw [mle_append, hb]
  unfold srcAt
  rw [sum_eq_mul_eq_mle]
  congr 1; funext s
  refine mle_congr _ (fun u hu => ?_)
  rw [hb] at hu
  unfold Router.srcBit
  rw [show (u + 2 ^ 6 * s) / 64 = s by omega, show (u + 2 ^ 6 * s) % 64 = u by omega]

/-- `W(u, h) = Σ_j eq(r_j, j) X(u, j) Q(h, j)`. -/
def routedTab (B : Nat → Bool) (rj : List R) (p uh : Nat) : R :=
  mle (fun j => mul (bitVal (C.srcBit (C.lane B j) (uh % 2 ^ p))) (bitVal (selected (C.lane B j) C.selectors (uh / 2 ^ p)))) rj

/-- What the lane rounds should sum to: `W~` at the routing point. -/
def laneSum (B : Nat → Bool) (rj rb rs rh : List R) : R :=
  mle (fun j => mul (srcAt C (C.lane B j) rb rs) (prodPhi (C.lane B) (fun f => f j) C.selectors rh)) rj

theorem mle_routedTab (B : Nat → Bool) (rj rb rs rh : List R) (hb : rb.length = 6) (hh : rh.length = varsOf C.selectors) :
    mle (routedTab C B rj (6 + rs.length)) (rb ++ rs ++ rh) = laneSum C B rj rb rs rh := by
  unfold routedTab laneSum
  rw [mle_swap (fun uh j => mul (bitVal (C.srcBit (C.lane B j) (uh % 2 ^ (6 + rs.length))))
    (bitVal (selected (C.lane B j) C.selectors (uh / 2 ^ (6 + rs.length)))))]
  congr 1; funext j
  have h := mle_mul_split (rb ++ rs) rh (fun u => (bitVal (C.srcBit (C.lane B j) u) : R)) (fun k => bitVal (selected (C.lane B j) C.selectors k))
  rw [List.length_append, hb, mle_srcBit C _ rb rs hb, mle_selected _ _ _ hh] at h
  rw [h, ← prodPhi_at (C.lane B) j]

/-- `R~(r_o, u, h)` on the Boolean `(u, h)`. -/
def tableTab (ro : List R) (uh : Nat) : R :=
  mle (fun o => bitVal (C.routing.table o (uh % 2 ^ (6 + C.routing.sourceVars)) (uh / 2 ^ (6 + C.routing.sourceVars)))) ro

/-- **The routing rounds' sum** is the extension of what the lanes' words route to. -/
theorem routed_ext (B : Nat → Bool) (ro rj : List R) :
    mle (fun j => mle (fun o => routed C.routing.table (2 ^ (6 + C.routing.sourceVars)) (2 ^ C.routing.indexVars) (C.srcBit (C.lane B j))
        (fun h => (bitVal (selected (C.lane B j) C.selectors h) : R)) o) ro) rj
      = cubeSum (twoTerms (routedTab C B rj (6 + C.routing.sourceVars)) (tableTab C ro)) (6 + C.routing.sourceVars + C.routing.indexVars) := by
  have hr : ∀ j o, routed C.routing.table (2 ^ (6 + C.routing.sourceVars)) (2 ^ C.routing.indexVars) (C.srcBit (C.lane B j))
        (fun h => (bitVal (selected (C.lane B j) C.selectors h) : R)) o
      = sumTo (fun uh => mul (mul (bitVal (C.srcBit (C.lane B j) (uh % 2 ^ (6 + C.routing.sourceVars))))
          (bitVal (selected (C.lane B j) C.selectors (uh / 2 ^ (6 + C.routing.sourceVars)))))
          (bitVal (C.routing.table o (uh % 2 ^ (6 + C.routing.sourceVars)) (uh / 2 ^ (6 + C.routing.sourceVars)))))
          (2 ^ (6 + C.routing.sourceVars + C.routing.indexVars)) := by
    intro j o
    rw [Nat.pow_add 2 (6 + C.routing.sourceVars), sumTo_mul_split]
    unfold routed
    refine sumTo_congr _ (fun h _ => sumTo_congr _ (fun u hu => ?_))
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hu, Nat.zero_add]
  simp only [hr, mle_sumTo, mle_scale]
  unfold cubeSum
  refine sumTo_congr _ (fun uh _ => ?_)
  rw [evalTerms_eq, evalWith_two, mle_scale_right]
  rfl

/-- The collision sums over the lanes, one for each one-hot field. -/
def collSums (b : Nat → Nat → Bool) (rj : List R) : List Selector → List R → List R
  | [], _ => []
  | .oneHot p v :: ds, h => mle (fun j => deltaStar (fun u => bitVal (b j (p + u))) (h.take v)) rj :: collSums b rj ds (h.drop v)
  | .bit _ :: ds, h => collSums b rj ds (h.drop 1)

theorem collSums_length (b : Nat → Nat → Bool) (rj : List R) : ∀ (ds : List Selector) (h : List R), (collSums b rj ds h).length = oneHots ds
  | [], _ => rfl
  | .oneHot _ _ :: ds, _ => congrArg (· + 1) (collSums_length b rj ds _)
  | .bit _ :: ds, _ => collSums_length b rj ds _

theorem mle_linComb_coll (b : Nat → Nat → Bool) (rj : List R) : ∀ (ds : List Selector) (h g : List R) (a : Nat → R),
    mle (fun j => linComb (a j) (collPhi b (fun f => f j) ds h) g) rj = linComb (mle a rj) (collSums b rj ds h) g
  | [], _, _, _ => rfl
  | .bit _ :: ds, h, g, a => mle_linComb_coll b rj ds _ g a
  | .oneHot _ _ :: _, _, [], _ => rfl
  | .oneHot p v :: ds, h, g :: gs, a => by
    show mle (fun j => linComb (add (a j) (mul g (deltaStar (fun u => bitVal (b j (p + u))) (h.take v)))) (collPhi b (fun f => f j) ds (h.drop v)) gs) rj
      = linComb (add (mle a rj) (mul g (mle (fun j => deltaStar (fun u => bitVal (b j (p + u))) (h.take v)) rj))) (collSums b rj ds (h.drop v)) gs
    rw [mle_linComb_coll b rj ds _ gs (fun j => add (a j) (mul g (deltaStar (fun u => bitVal (b j (p + u))) (h.take v)))), mle_add, mle_scale]

/-- **The lane rounds' sum.** -/
theorem lane_cubeSum (B : Nat → Bool) (rj rb rs rh g : List R) :
    cubeSum (laneTerms (C.lane B) (eqTab rj) (fun j => srcAt C (C.lane B j) rb rs) C.selectors rh g) rj.length
      = linComb (laneSum C B rj rb rs rh) (collSums (C.lane B) rj C.selectors rh) g := by
  unfold laneSum
  rw [← mle_linComb_coll, ← sum_eq_mul_eq_mle]
  exact sumTo_congr _ (fun j _ => by rw [evalTerms_eq]; exact evalWith_lane (C.lane B) (fun f => f j) _ _ _ _ _)

end Reductions

/-! ## 10. The protocol -/

section Protocol

variable {R : Type} [LawfulField R]

/-- The Boolean of a proposition. -/
noncomputable def holds (p : Prop) : Bool := @decide p (Classical.propDecidable p)

theorem holds_iff {p : Prop} : holds p = true ↔ p := @decide_eq_true_iff p (Classical.propDecidable p)

theorem holds_false {p : Prop} : holds p = false ↔ ¬ p := @decide_eq_false_iff_not p (Classical.propDecidable p)

/-- `BinaryRouterProof::evals`, indexed by source word, by selector, and by selector for the second points. -/
structure Values (R : Type) where
  source : Nat → R
  sel : Nat → R
  second : Nat → R

/-- A prover: each message may depend on every challenge drawn before it. -/
structure Prover (R : Type) where
  output : (ro rj : List R) → R
  route : (ro rj : List R) → List R → UniPoly R
  routed : (ro rj rr : List R) → R
  lane : (ro rj rr g : List R) → List R → UniPoly R
  values : (ro rj rr g z : List R) → Values R

namespace Router
variable (C : Router)

/-- Variables of the source point. -/
def srcVars : Nat := 6 + C.routing.sourceVars

/-- `summand` of the Rust: the product of the source and the selectors, then a weighted collision term
for each one-hot field. -/
def summand (rs rh g : List R) (V : Values R) : R :=
  linComb (mul (sumTo (fun s => mul (eqTab rs s) (V.source s)) (2 ^ rs.length)) (prodFactors C.selectors rh V.sel))
    (collisions C.selectors rh V.sel V.second) g

/-- What `verify_in` checks of the messages. -/
def Checks [DecidableEq R] (P : Prover R) (ro rj rr g z : List R) : Prop :=
  DigitsRegular C.selectors (rr.drop C.srcVars)
    ∧ scRun (P.route ro rj) (fun _ => 2) [] (P.output ro rj) rr
        = some (mul (P.routed ro rj rr) (C.routing.eval ro (rr.take C.srcVars) (rr.drop C.srcVars)))
    ∧ scRun (P.lane ro rj rr g) (fun _ => laneDegree C.selectors) [] (P.routed ro rj rr) z
        = some (mul (eqPoints rj z) (C.summand ((rr.take C.srcVars).drop 6) (rr.drop C.srcVars) g (P.values ro rj rr g z)))

/-- The remaining obligations of `verify_at`. The claimed output is supplied by the
calling reduction, so it contributes no opening on the host. -/
def Inputs (B : Nat → Bool) (P : Prover R) (ro rj rr g z : List R) : Prop :=
  (∀ s, s < 2 ^ C.routing.sourceVars → (P.values ro rj rr g z).source s
        = tableAt B (liftPt C.posVars (64 * C.sources.getD s 0) ((rr.take C.srcVars).take 6) z))
    ∧ SelClaims B C.posVars z C.selectors (rr.drop C.srcVars) (P.values ro rj rr g z).sel (P.values ro rj rr g z).second

/-- The claims `verify_in` returns, each on the committed table. -/
def Claims (B : Nat → Bool) (P : Prover R) (ro rj rr g z : List R) : Prop :=
  P.output ro rj = tableAt B (liftPt C.posVars (64 * C.output) ro rj)
    ∧ C.Inputs B P ro rj rr g z

/-- Routing rounds, collision weights, lane rounds. The output point is already fixed. -/
noncomputable def reduces [DecidableEq R] (B : Nat → Bool) (P : Prover R) (pre t : List R) : Bool :=
  let rr := t.take (C.srcVars + C.routing.indexVars)
  let tail := t.drop (C.srcVars + C.routing.indexVars)
  let g := tail.take (oneHots C.selectors)
  let z := tail.drop (oneHots C.selectors)
  holds (C.Checks P (pre.take 6) (pre.drop 6) rr g z ∧ C.Inputs B P (pre.take 6) (pre.drop 6) rr g z)

/-- Challenges in the order drawn: `r_o, r_j`, the routing point, the collision weights, the lane point. -/
def challenges (n : Nat) : Nat := (6 + n) + ((C.srcVars + C.routing.indexVars) + (oneHots C.selectors + n))

/-- The verifier's checks pass and its claims are true of the committed table. -/
def Accepts [DecidableEq R] (B : Nat → Bool) (n : Nat) (P : Prover R) (t : List R) : Prop :=
  let ro := t.take 6
  let rj := (t.drop 6).take n
  let rest := t.drop (6 + n)
  let rr := rest.take (C.srcVars + C.routing.indexVars)
  let tail := rest.drop (C.srcVars + C.routing.indexVars)
  C.Checks P ro rj rr (tail.take (oneHots C.selectors)) (tail.drop (oneHots C.selectors))
    ∧ C.Claims B P ro rj rr (tail.take (oneHots C.selectors)) (tail.drop (oneHots C.selectors))

noncomputable def accepts [DecidableEq R] (B : Nat → Bool) (n : Nat) (P : Prover R) (t : List R) : Bool :=
  holds (C.Accepts B n P t)

/-- The error's numerator: the zero test, the routing rounds, the weights, the lane rounds. -/
def error (n : Nat) : Nat :=
  (6 + n) + (2 * (C.srcVars + C.routing.indexVars) + (1 + laneDegree C.selectors * n))

end Router

variable (C : Router)

/-- When the claims are true, the verifier's last value is the lane summand on the tables' extensions. -/
theorem summand_true (h2 : Char2 R) (hfit : C.Fits) (B : Nat → Bool) (P : Prover R) (ro rj rr g z : List R)
    (hrr : rr.length = C.srcVars + C.routing.indexVars) (hz : rj.length = z.length) (hc : C.Inputs B P ro rj rr g z) :
    mul (eqPoints rj z) (C.summand ((rr.take C.srcVars).drop 6) (rr.drop C.srcVars) g (P.values ro rj rr g z))
      = evalMle (laneTerms (C.lane B) (eqTab rj) (fun j => srcAt C (C.lane B j) ((rr.take C.srcVars).take 6) ((rr.take C.srcVars).drop 6))
          C.selectors (rr.drop C.srcVars) g) z := by
  have hsv : C.srcVars = 6 + C.routing.sourceVars := rfl
  have l0 : (rr.take C.srcVars).length = C.srcVars := by rw [List.length_take]; omega
  have l1 : ((rr.take C.srcVars).take 6).length = 6 := by rw [List.length_take]; omega
  have l2 : ((rr.take C.srcVars).drop 6).length = C.routing.sourceVars := by rw [List.length_drop]; omega
  have l3 : (rr.drop C.srcVars).length = varsOf C.selectors := by rw [List.length_drop, hfit.digits]; omega
  obtain ⟨c2, c3⟩ := hc
  obtain ⟨e1, e2⟩ := sel_values h2 B C.posVars z C.selectors _ _ _ l3 hfit.oneHot hfit.bit c3
  rw [evalMle_eq, evalWith_lane (C.lane B) (fun f => mle f z), mle_eqTab rj z hz]
  unfold Router.summand
  rw [e1, e2]
  congr 2
  show mul _ _ = mul _ _
  congr 1
  unfold srcAt
  rw [mle_sumTo]
  refine sumTo_congr _ (fun s hs => ?_)
  rw [l2] at hs
  have hsrc := hfit.sources s hs
  rw [c2 s hs, tableAt_lift B C.posVars _ _ z (by rw [l1]; omega) (by rw [l1]; omega), mle_scale]
  rfl

/-- The output claim, over the lanes. -/
theorem output_true (hfit : C.Fits) (B : Nat → Bool) (ro rj : List R) (hro : ro.length = 6) :
    tableAt B (liftPt C.posVars (64 * C.output) ro rj)
      = mle (fun j => mle (fun o => bitVal (C.outBit (C.lane B j) o)) ro) rj := by
  have := hfit.output
  rw [tableAt_lift B C.posVars _ _ _ (by rw [hro]; omega) (by rw [hro]; omega)]
  rfl

end Protocol

/-! ## 11. Soundness -/

section Sound

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- With the sums not what the claim says, few weights hide it. -/
theorem weights_count (S : List R) (hS : S.Nodup) (as : List R) (a : R) (h : a ≠ zero ∨ ∃ x, x ∈ as ∧ x ≠ zero) :
    ((tuples S as.length).filter (fun gs => decide (linComb a as gs = zero))).length * S.length ≤ 1 * S.length ^ as.length := by
  rw [Nat.one_mul]
  by_cases hx : ∃ x, x ∈ as ∧ x ≠ zero
  · exact affine_zero_count S hS as a hx
  · have ha : a ≠ zero := h.resolve_right hx
    have hz : ∀ x, x ∈ as → x = zero := fun x hm => Classical.byContradiction (fun hne => hx ⟨x, hm, hne⟩)
    rw [List.filter_eq_nil_iff.mpr (fun gs _ => by
      rw [linComb_allZero a as gs hz]; simp [ha])]
    simp

omit [LawfulField R] [DecidableEq R] in
theorem count_none (S : List R) (m X : Nat) (B : List R → Bool) (h : ∀ t, t ∈ tuples S m → B t = false) :
    ((tuples S m).filter B).length * S.length ≤ X * S.length ^ m := by
  rw [List.filter_eq_nil_iff.mpr (fun t ht => by simp [h t ht])]
  simp

variable (C : Router)

/-- **The lane rounds.** If `w` is not the lane sum, or a collision sum is not zero, the weights and the
lane point pass on at most a `(1 + D n) / |S|` fraction. -/
theorem lane_phase (S : List R) (hS : S.Nodup) (B : Nat → Bool) (n : Nat) (rj rb rs rh : List R) (hrj : rj.length = n) (w : R)
    (Q : List R → List R → UniPoly R)
    (hne : w ≠ laneSum C B rj rb rs rh ∨ ∃ x, x ∈ collSums (C.lane B) rj C.selectors rh ∧ x ≠ zero) :
    ((tuples S (oneHots C.selectors + n)).filter (fun t =>
        decide (scRun (Q (t.take (oneHots C.selectors))) (fun _ => laneDegree C.selectors) [] w (t.drop (oneHots C.selectors))
          = some (evalMle (laneTerms (C.lane B) (eqTab rj) (fun j => srcAt C (C.lane B j) rb rs) C.selectors rh (t.take (oneHots C.selectors)))
              (t.drop (oneHots C.selectors)))))).length * S.length
      ≤ (1 + laneDegree C.selectors * n) * S.length ^ (oneHots C.selectors + n) := by
  have hw := weights_count S hS (collSums (C.lane B) rj C.selectors rh) (sub (laneSum C B rj rb rs rh) w)
    (hne.imp (fun h h0 => h (eq_of_sub_eq_zero h0).symm) id)
  rw [collSums_length] at hw
  refine count_compose S _ n 1 _ _ _ hw (fun g hg hgb => ?_)
  have hgl := tuples_length S _ g hg
  have hclaim : w ≠ cubeSum (laneTerms (C.lane B) (eqTab rj) (fun j => srcAt C (C.lane B j) rb rs) C.selectors rh g) n := by
    rw [← hrj, lane_cubeSum]
    intro h
    apply of_decide_eq_false hgb
    rw [sub_eq_add_neg, add_comm, linComb_add, ← h, add_left_neg]
  have h := sumcheck_sound_terms S hS n _ (laneTerms_full (C.lane B) (eqTab rj) (fun j => srcAt C (C.lane B j) rb rs) C.selectors rh g)
    (fun _ => laneDegree C.selectors) (laneTerms_deg _ _ _ _ _ _) (Q g) w hclaim
  rw [degSum_const _ (laneDegree C.selectors) n 0 (fun _ _ => rfl), Nat.mul_comm n] at h
  rwa [List.filter_congr (fun z _ => by rw [List.take_left' hgl, List.drop_left' hgl])]

omit [DecidableEq R] in
/-- The collision sum of a field is a form in its digit's point alone. -/
theorem collSum_form (h2 : Char2 R) (b : Nat → Nat → Bool) (p : Nat) (rj r : List R) (hr : Regular r) :
    mle (fun j => deltaStar (fun u => (bitVal (b j (p + u)) : R)) r) rj
      = frobForm (fun k k' => mle (fun j => pairTab (fun u => bitVal (b j (p + u))) k k') rj) r := by
  have hb : ∀ j, IsBits (fun u => (bitVal (b j (p + u)) : R)) r.length := fun j k _ => by
    show bitVal (b j (p + k)) = zero ∨ bitVal (b j (p + k)) = one
    cases b j (p + k)
    · exact Or.inl rfl
    · exact Or.inr rfl
  simp only [fun j => deltaStar_eq_frobForm h2 (fun u => (bitVal (b j (p + u)) : R)) r (hb j) hr]
  rw [← sum_eq_mul_eq_mle, ← frobForm_sumTo]
  congr 1; funext k k'
  rw [sum_eq_mul_eq_mle]

/-- **The routing point against a field with two bits set.** -/
theorem coll_zero_count (h2 : Char2 R) (S : List R) (hS : S.Nodup) (b : Nat → Nat → Bool) (rj : List R) : ∀ (ds : List Selector),
    (∃ p v k k', Selector.oneHot p v ∈ ds ∧ k < 2 ^ v ∧ k' < 2 ^ v ∧ mle (fun j => pairTab (fun u => (bitVal (b j (p + u)) : R)) k k') rj ≠ zero) →
    ((tuples S (varsOf ds)).filter (fun h => holds (DigitsRegular ds h ∧ ∀ x, x ∈ collSums b rj ds h → x = zero))).length * S.length
      ≤ 3 * varsOf ds * S.length ^ varsOf ds
  | [], ⟨_, _, _, _, h, _⟩ => absurd h List.not_mem_nil
  | .bit p :: ds, ⟨p', v, k, k', hm, hk, hk', hne⟩ => by
    have hm' : Selector.oneHot p' v ∈ ds := by
      rcases List.mem_cons.mp hm with h | h
      · exact absurd h (by simp)
      · exact h
    have ih := coll_zero_count h2 S hS b rj ds ⟨p', v, k, k', hm', hk, hk', hne⟩
    refine count_weaken S _ (3 * varsOf ds) _ _ (by show _ ≤ 3 * (1 + varsOf ds); omega) ?_
    refine count_pad_left S 1 (varsOf ds) _ _ _ (fun a ha s _ => ?_) ih
    have hal := tuples_length S 1 a ha
    have : (a ++ s).drop 1 = s := List.drop_left' hal
    simp only [DigitsRegular, collSums, this]
  | .oneHot p v :: ds, ⟨p', v', k, k', hm, hk, hk', hne⟩ => by
    by_cases hm' : Selector.oneHot p' v' ∈ ds
    · have ih := coll_zero_count h2 S hS b rj ds ⟨p', v', k, k', hm', hk, hk', hne⟩
      refine count_weaken S _ (3 * varsOf ds) _ _ (by show _ ≤ 3 * (v + varsOf ds); omega) ?_
      refine count_mono S _ _ _ (fun t => holds (DigitsRegular ds (t.drop v) ∧ ∀ x, x ∈ collSums b rj ds (t.drop v) → x = zero))
        (fun t _ h => ?_) (count_pad_left S v (varsOf ds) _ _ _ (fun a ha s _ => ?_) ih)
      · obtain ⟨h1, h3⟩ := holds_iff.mp h
        exact holds_iff.mpr ⟨h1.2, fun x hx => h3 x (List.mem_cons_of_mem _ hx)⟩
      · have hal := tuples_length S v a ha
        have : (a ++ s).drop v = s := List.drop_left' hal
        simp only [this]
    · have he : Selector.oneHot p' v' = .oneHot p v := (List.mem_cons.mp hm).resolve_right hm'
      injection he with e1 e2
      subst e1 e2
      have hz := frobForm_zero_count S hS (fun k k' => mle (fun j => pairTab (fun u => (bitVal (b j (p' + u)) : R)) k k') rj) v' ⟨k, k', hk, hk', hne⟩
      refine count_weaken S _ (3 * v') _ _ (by show _ ≤ 3 * (v' + varsOf ds); omega) ?_
      refine count_mono S _ _ _ (fun t => decide (frobForm (fun k k' => mle (fun j => pairTab (fun u => (bitVal (b j (p' + u)) : R)) k k') rj) (t.take v') = zero))
        (fun t _ h => ?_) (count_pad_right S v' (varsOf ds) _ _ _ (fun a ha s _ => ?_) hz)
      · obtain ⟨h1, h3⟩ := holds_iff.mp h
        apply decide_eq_true
        rw [← collSum_form h2 b p' rj _ h1.1]
        exact h3 _ List.mem_cons_self
      · have hal := tuples_length S v' a ha
        have : (a ++ s).take v' = a := List.take_left' hal
        simp only [this]

/-- Dropping the output opening from a successful host proof gives an input-only reduction. -/
theorem accepts_reduces (B : Nat → Bool) (n : Nat) (P : Prover R) (pre t : List R)
    (hp : pre.length = 6 + n) (ha : C.accepts B n P (pre ++ t) = true) :
    C.reduces B P pre t = true := by
  have h := holds_iff.mp ha
  have e1 : (pre ++ t).take 6 = pre.take 6 := List.take_append_of_le_length (by omega)
  have e2 : ((pre ++ t).drop 6).take n = pre.drop 6 := by
    rw [List.drop_append_of_le_length (by omega)]; exact List.take_left' (by rw [List.length_drop]; omega)
  have e3 : (pre ++ t).drop (6 + n) = t := List.drop_left' hp
  unfold Router.Accepts at h
  simp only [e1, e2, e3] at h
  exact holds_iff.mpr ⟨h.1, h.2.2⟩

/-- **The end of a run**, from the routing point on: when the checks that precede the lane rounds leave a
false lane claim, at most a `(1 + D n) / |S|` fraction of the rest is accepted. -/
theorem tail_phase (h2 : Char2 R) (hfit : C.Fits) (S : List R) (hS : S.Nodup) (B : Nat → Bool) (n : Nat) (P : Prover R) (pre rr : List R)
    (hpre : pre.length = 6 + n) (hrr : rr.length = C.srcVars + C.routing.indexVars)
    (hne : DigitsRegular C.selectors (rr.drop C.srcVars) →
      scRun (P.route (pre.take 6) (pre.drop 6)) (fun _ => 2) [] (P.output (pre.take 6) (pre.drop 6)) rr
        = some (mul (P.routed (pre.take 6) (pre.drop 6) rr) (C.routing.eval (pre.take 6) (rr.take C.srcVars) (rr.drop C.srcVars))) →
      P.routed (pre.take 6) (pre.drop 6) rr ≠ laneSum C B (pre.drop 6) ((rr.take C.srcVars).take 6) ((rr.take C.srcVars).drop 6) (rr.drop C.srcVars)
        ∨ ∃ x, x ∈ collSums (C.lane B) (pre.drop 6) C.selectors (rr.drop C.srcVars) ∧ x ≠ zero) :
    ((tuples S (oneHots C.selectors + n)).filter (fun t => C.reduces B P pre (rr ++ t))).length * S.length
      ≤ (1 + laneDegree C.selectors * n) * S.length ^ (oneHots C.selectors + n) := by
  have hrj : (pre.drop 6).length = n := by rw [List.length_drop]; omega
  have cut : ∀ t, C.reduces B P pre (rr ++ t) = true ↔
      C.Checks P (pre.take 6) (pre.drop 6) rr (t.take (oneHots C.selectors)) (t.drop (oneHots C.selectors))
        ∧ C.Inputs B P (pre.take 6) (pre.drop 6) rr (t.take (oneHots C.selectors)) (t.drop (oneHots C.selectors)) := by
    intro t
    simp only [Router.reduces, List.take_left' hrr, List.drop_left' hrr, holds_iff]
  by_cases hbefore : DigitsRegular C.selectors (rr.drop C.srcVars) ∧
      scRun (P.route (pre.take 6) (pre.drop 6)) (fun _ => 2) [] (P.output (pre.take 6) (pre.drop 6)) rr
        = some (mul (P.routed (pre.take 6) (pre.drop 6) rr) (C.routing.eval (pre.take 6) (rr.take C.srcVars) (rr.drop C.srcVars)))
  · refine count_mono S _ _ _ _ (fun t ht h => ?_) (lane_phase C S hS B n (pre.drop 6) ((rr.take C.srcVars).take 6) ((rr.take C.srcVars).drop 6)
      (rr.drop C.srcVars) hrj (P.routed (pre.take 6) (pre.drop 6) rr) (P.lane (pre.take 6) (pre.drop 6) rr) (hne hbefore.1 hbefore.2))
    have htl := tuples_length S _ t ht
    obtain ⟨hch, hcl⟩ := (cut t).mp h
    apply decide_eq_true
    rw [hch.2.2, summand_true C h2 hfit B P _ _ _ _ _ hrr (by rw [hrj, List.length_drop]; omega) hcl]
  · refine count_none S _ _ _ (fun t _ => ?_)
    exact Bool.eq_false_iff.mpr (fun h => hbefore ⟨((cut t).mp h).1.1, ((cut t).mp h).1.2.1⟩)

/-- At *any* supplied point (bit ++ lane), a wrong value for the multilinear
extension of the public routing survives at most `2(p+q)+1+D n` over the
challenge set size. No hypothesis or claim about an output table occurs here. -/
theorem binaryRouter_reduce_sound (h2 : Char2 R) (hfit : C.Fits) (S : List R) (hS : S.Nodup)
    (n : Nat) (B : Nat → Bool) (P : Prover R) (pre : List R) (hpl : pre.length = 6 + n)
    (hne : P.output (pre.take 6) (pre.drop 6) ≠
      mle (fun j => mle (fun o => routed C.routing.table (2 ^ (6 + C.routing.sourceVars))
        (2 ^ C.routing.indexVars) (C.srcBit (C.lane B j))
        (fun h => bitVal (selected (C.lane B j) C.selectors h)) o) (pre.take 6)) (pre.drop 6)) :
    ((tuples S ((C.srcVars + C.routing.indexVars) + (oneHots C.selectors + n))).filter
      (C.reduces B P pre)).length * S.length ≤
      (2 * (C.srcVars + C.routing.indexVars) + (1 + laneDegree C.selectors * n)) *
        S.length ^ ((C.srcVars + C.routing.indexVars) + (oneHots C.selectors + n)) := by
  have hsv : C.srcVars = 6 + C.routing.sourceVars := rfl
  have hro : (pre.take 6).length = 6 := by rw [List.length_take]; omega
  rw [routed_ext C B, ← hsv] at hne
  have hr := sumcheck_sound_terms S hS (C.srcVars + C.routing.indexVars) _ (twoTerms_valid _ _) (fun _ => 2) (twoTerms_deg _ _)
    (P.route (pre.take 6) (pre.drop 6)) _ hne
  rw [degSum_const _ 2 _ 0 (fun _ _ => rfl), Nat.mul_comm _ 2] at hr
  refine count_compose S _ _ _ _ _ _ hr (fun rr hrr hnot => ?_)
  have hrl := tuples_length S _ rr hrr
  refine tail_phase C h2 hfit S hS B n P pre rr hpl hrl (fun _ hrun => Or.inl (fun hw => ?_))
  apply of_decide_eq_false hnot
  have l0 : (rr.take C.srcVars).length = C.srcVars := by rw [List.length_take]; omega
  have l1 : ((rr.take C.srcVars).take 6).length = 6 := by rw [List.length_take]; omega
  have l2 : ((rr.take C.srcVars).drop 6).length = C.routing.sourceVars := by rw [List.length_drop]; omega
  have l3 : (rr.drop C.srcVars).length = C.routing.indexVars := by rw [List.length_drop]; omega
  have hW := mle_routedTab C B (pre.drop 6) ((rr.take C.srcVars).take 6) ((rr.take C.srcVars).drop 6) (rr.drop C.srcVars) l1 (by rw [l3, hfit.digits])
  rw [l2, List.take_append_drop, List.take_append_drop] at hW
  rw [hrun, hw, C.routing.eval_eq h2 _ _ _ hro (by rw [l0]; rfl) l3, List.take_append_drop, evalMle_eq, evalWith_two, ← hW]
  rfl

/-- **Soundness of the router.** If the committed table has a lane that is not `LaneOk` (a one-hot field
with two bits set, or an output word that is not the routing of the lane's sources by its selector), then
for any prover the verifier accepts on at most an `error n / |S|` fraction of the challenges, with
`error n = (6 + n) + 2 (p + q) + 1 + D n`: `2^n` lanes, `p + q` routing rounds, lane rounds of degree `D`. -/
theorem binaryRouter_sound (h2 : Char2 R) (hfit : C.Fits) (S : List R) (hS : S.Nodup) (n : Nat) (B : Nat → Bool)
    (hbad : ∃ j, j < 2 ^ n ∧ ¬ C.LaneOk R (C.lane B j)) (P : Prover R) :
    ((tuples S (C.challenges n)).filter (C.accepts B n P)).length * S.length ≤ C.error n * S.length ^ C.challenges n := by
  obtain ⟨j₀, hj₀, hbad⟩ := hbad
  have hsv : C.srcVars = 6 + C.routing.sourceVars := rfl
  by_cases hsel : ∀ d, d ∈ C.selectors → d.AtMostOne (C.lane B j₀)
  · -- an output bit is wrong
    obtain ⟨o₀, ho₀, hwrong⟩ : ∃ o, o < 64 ∧ (bitVal (C.outBit (C.lane B j₀) o) : R)
        ≠ routed C.routing.table (2 ^ (6 + C.routing.sourceVars)) (2 ^ C.routing.indexVars) (C.srcBit (C.lane B j₀))
          (fun h => bitVal (selected (C.lane B j₀) C.selectors h)) o := by
      apply Classical.byContradiction
      intro hno
      exact hbad ⟨hsel, fun o ho => Classical.byContradiction (fun h => hno ⟨o, ho, h⟩)⟩
    let defect : Nat → R := fun x => sub (bitVal (C.outBit (C.lane B (x / 64)) (x % 64)))
      (routed C.routing.table (2 ^ (6 + C.routing.sourceVars)) (2 ^ C.routing.indexVars) (C.srcBit (C.lane B (x / 64)))
        (fun h => bitVal (selected (C.lane B (x / 64)) C.selectors h)) (x % 64))
    have hdef : ∃ x, x < 2 ^ (6 + n) ∧ defect x ≠ zero := by
      refine ⟨o₀ + 64 * j₀, by rw [Nat.pow_add]; omega, fun h => hwrong ?_⟩
      have e1 : (o₀ + 64 * j₀) / 64 = j₀ := by omega
      have e2 : (o₀ + 64 * j₀) % 64 = o₀ := by omega
      have h' := eq_of_sub_eq_zero h
      rwa [e1, e2] at h'
    refine count_compose S (6 + n) _ (6 + n) _ _ _ (mle_zero_count S hS defect (6 + n) hdef) (fun pre hpre hnz => ?_)
    have hpl := tuples_length S _ pre hpre
    have hro : (pre.take 6).length = 6 := by rw [List.length_take]; omega
    have hrj : (pre.drop 6).length = n := by rw [List.length_drop]; omega
    have hne : tableAt B (liftPt C.posVars (64 * C.output) (pre.take 6) (pre.drop 6))
        ≠ cubeSum (twoTerms (routedTab C B (pre.drop 6) C.srcVars) (tableTab C (pre.take 6))) (C.srcVars + C.routing.indexVars) := by
      intro h
      apply of_decide_eq_false hnz
      rw [output_true C hfit B _ _ hro, hsv, ← routed_ext C B] at h
      have h' := (LawfulIntegralDomain.sub_eq_zero_iff _ _).mpr h
      rw [← mle_sub] at h'
      rw [← h']
      conv => lhs; rw [← List.take_append_drop 6 pre, mle_append, hro]
      congr 1; funext j
      rw [← mle_sub]
      refine mle_congr _ (fun o ho => ?_)
      rw [hro] at ho
      show sub (bitVal (C.outBit (C.lane B ((o + 2 ^ 6 * j) / 64)) ((o + 2 ^ 6 * j) % 64))) _ = _
      rw [show (o + 2 ^ 6 * j) / 64 = j by omega, show (o + 2 ^ 6 * j) % 64 = o by omega]
    by_cases hy : P.output (pre.take 6) (pre.drop 6) = tableAt B (liftPt C.posVars (64 * C.output) (pre.take 6) (pre.drop 6))
    · refine count_mono S _ _ _ _ (fun t _ => accepts_reduces C B n P pre t hpl)
        (binaryRouter_reduce_sound C h2 hfit S hS n B P pre hpl ?_)
      rw [hy, routed_ext C B, ← hsv]
      exact hne
    · refine count_none S _ _ _ (fun t ht => ?_)
      refine holds_false.mpr (fun h => hy ?_)
      have e1 : (pre ++ t).take 6 = pre.take 6 := List.take_append_of_le_length (by omega)
      have e2 : ((pre ++ t).drop 6).take n = pre.drop 6 := by
        rw [List.drop_append_of_le_length (by omega)]; exact List.take_left' hrj
      have := h.2.1
      rwa [e1, e2] at this
  · -- a one-hot field has two bits set
    obtain ⟨p, v, k, k', hm, hk, hk', hpair⟩ : ∃ p v k k', Selector.oneHot p v ∈ C.selectors ∧ k < 2 ^ v ∧ k' < 2 ^ v
        ∧ pairTab (fun u => (bitVal (C.lane B j₀ (p + u)) : R)) k k' ≠ zero := by
      apply Classical.byContradiction
      intro hno
      apply hsel
      intro d hd
      cases d with
      | bit p => trivial
      | oneHot p v =>
        intro k k' hk hk' h1 h3
        apply Classical.byContradiction
        intro hkk
        refine hno ⟨p, v, k, k', hd, hk, hk', ?_⟩
        unfold pairTab
        rw [ite_eq_right hkk]
        show mul (bitVal (C.lane B j₀ (p + k))) (bitVal (C.lane B j₀ (p + k'))) ≠ zero
        rw [h1, h3]
        show mul one one ≠ zero
        rw [mul_one]
        exact fun h => LawfulIntegralDomain.zero_ne_one h.symm
    have hq : C.routing.indexVars ≤ 2 * C.srcVars := by rw [hsv]; cases C.routing <;> decide
    have hj := mle_zero_count S hS (fun j => pairTab (fun u => (bitVal (C.lane B j (p + u)) : R)) k k') n ⟨j₀, hj₀, hpair⟩
    refine count_weaken S _ (n + (3 * C.routing.indexVars + (1 + laneDegree C.selectors * n))) _ _ (by unfold Router.error; omega) ?_
    refine count_compose S (6 + n) _ n _ (fun pre => decide (mle (fun j => pairTab (fun u => (bitVal (C.lane B j (p + u)) : R)) k k') (pre.drop 6) = zero)) _
      (count_pad_left S 6 n n _ _ (fun a ha s _ => by rw [List.drop_left' (tuples_length S 6 a ha)]) hj) (fun pre hpre hnz => ?_)
    have hpl := tuples_length S _ pre hpre
    have hz := coll_zero_count h2 S hS (C.lane B) (pre.drop 6) C.selectors ⟨p, v, k, k', hm, hk, hk', of_decide_eq_false hnz⟩
    rw [hfit.digits] at hz
    refine count_compose S _ _ (3 * C.routing.indexVars) _
      (fun rr => holds (DigitsRegular C.selectors (rr.drop C.srcVars) ∧ ∀ x, x ∈ collSums (C.lane B) (pre.drop 6) C.selectors (rr.drop C.srcVars) → x = zero)) _
      (count_pad_left S C.srcVars C.routing.indexVars _ _ _ (fun a ha s _ => by simp only [List.drop_left' (tuples_length S _ a ha)]) hz) (fun rr hrr hnot => ?_)
    refine count_mono S _ _ _ _ (fun t _ => accepts_reduces C B n P pre (rr ++ t) hpl)
      (tail_phase C h2 hfit S hS B n P pre rr hpl (tuples_length S _ rr hrr) (fun hreg _ => Or.inr ?_))
    apply Classical.byContradiction
    intro hno
    exact holds_false.mp hnot ⟨hreg, fun x hx => Classical.byContradiction (fun h => hno ⟨x, hx, h⟩)⟩

end Sound

/-! ## 12. Completeness -/

section Complete

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- The rounds of the true round polynomials end at the summand's extension. -/
theorem scRun_roundPoly (ts : List (Term R)) (hv : TermsValid ts) (d N : Nat) (hd : ∀ t, t ∈ ts → ∀ i, termDeg t i ≤ d) :
    ∀ (rs pref : List R), pref.length + rs.length = N →
      scRun (fun pref => roundPoly (foldTermsAll ts pref) (N - pref.length - 1)) (fun _ => d) pref
        (cubeSum (foldTermsAll ts pref) rs.length) rs = some (evalMle ts (pref ++ rs))
  | [], pref, _ => by
    show some (add zero (evalTerms (foldTermsAll ts pref) 0)) = _
    rw [zero_add, evalTerms_foldTermsAll, List.append_nil]
  | r :: rs, pref, h => by
    have hm : N - pref.length - 1 = rs.length := by simp only [List.length_cons] at h; omega
    have hvp := foldTermsAll_valid pref hv
    have hlen : (roundPoly (foldTermsAll ts pref) rs.length).coeffs.length ≤ d + 1 := roundPoly_length _ _ _ (fun t ht => by
      have := foldTermsAll_deg (D := fun _ => d) pref (s := 0) (fun t ht i => hd t ht i) t ht 0
      exact this)
    have ih := scRun_roundPoly ts hv d N hd rs (pref ++ [r]) (by simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢; omega)
    rw [foldTermsAll_snoc] at ih
    unfold scRun
    simp only [hm]
    rw [ite_eq_left ⟨hlen, by rw [roundPoly_eval hvp, roundPoly_eval hvp, List.length_cons, cubeSum_succ]⟩, roundPoly_eval hvp, ih,
      List.append_assoc, List.singleton_append]

theorem scRun_honest (ts : List (Term R)) (hv : TermsValid ts) (d : Nat) (hd : ∀ t, t ∈ ts → ∀ i, termDeg t i ≤ d) (rs : List R) (N : Nat)
    (hN : rs.length = N) :
    scRun (fun pref => roundPoly (foldTermsAll ts pref) (N - pref.length - 1)) (fun _ => d) [] (cubeSum ts N) rs = some (evalMle ts rs) := by
  have := scRun_roundPoly ts hv d N hd rs [] (by simpa using hN)
  rwa [hN] at this

omit [DecidableEq R] in
theorem selClaims_exist (B : Nat → Bool) (posVars : Nat) (z : List R) : ∀ (ds : List Selector) (h : List R),
    ∃ q q' : Nat → R, SelClaims B posVars z ds h q q'
  | [], _ => ⟨fun _ => zero, fun _ => zero, trivial⟩
  | .oneHot p v :: ds, h => by
    obtain ⟨q, q', hq⟩ := selClaims_exist B posVars z ds (h.drop v)
    exact ⟨fun i => Nat.casesOn i (tableAt B (liftPt posVars p (h.take v) z)) q,
      fun i => Nat.casesOn i (tableAt B (liftPt posVars p ((h.take v).map rPrime) z)) q', rfl, rfl, hq⟩
  | .bit p :: ds, h => by
    obtain ⟨q, q', hq⟩ := selClaims_exist B posVars z ds (h.drop 1)
    exact ⟨fun i => Nat.casesOn i (tableAt B (liftPt posVars p [] z)) q, fun i => Nat.casesOn i zero q', rfl, hq⟩

variable (C : Router)

/-- The prover that follows the protocol on the committed table. -/
noncomputable def honest (B : Nat → Bool) (n : Nat) : Prover R where
  output ro rj := tableAt B (liftPt C.posVars (64 * C.output) ro rj)
  route ro rj pref := roundPoly (foldTermsAll (twoTerms (routedTab C B rj C.srcVars) (tableTab C ro)) pref)
    (C.srcVars + C.routing.indexVars - pref.length - 1)
  routed _ rj rr := laneSum C B rj ((rr.take C.srcVars).take 6) ((rr.take C.srcVars).drop 6) (rr.drop C.srcVars)
  lane _ rj rr g pref := roundPoly (foldTermsAll (laneTerms (C.lane B) (eqTab rj)
    (fun j => srcAt C (C.lane B j) ((rr.take C.srcVars).take 6) ((rr.take C.srcVars).drop 6)) C.selectors (rr.drop C.srcVars) g) pref) (n - pref.length - 1)
  values _ _ rr _ z :=
    ⟨fun s => tableAt B (liftPt C.posVars (64 * C.sources.getD s 0) ((rr.take C.srcVars).take 6) z),
      (selClaims_exist B C.posVars z C.selectors (rr.drop C.srcVars)).choose,
      (selClaims_exist B C.posVars z C.selectors (rr.drop C.srcVars)).choose_spec.choose⟩

/-- Fields with at most one bit set have no collision sum. -/
theorem collSums_zero (h2 : Char2 R) (b : Nat → Nat → Bool) (rj : List R) : ∀ (ds : List Selector) (h : List R), h.length = varsOf ds →
    DigitsRegular ds h → (∀ j, j < 2 ^ rj.length → ∀ d, d ∈ ds → d.AtMostOne (b j)) → ∀ x, x ∈ collSums b rj ds h → x = zero
  | [], _, _, _, _, _, hx => absurd hx List.not_mem_nil
  | .bit _ :: ds, h, hl, hr, hone, x, hx =>
    collSums_zero h2 b rj ds (h.drop 1) (by have : h.length = 1 + varsOf ds := hl; rw [List.length_drop]; omega) hr
      (fun j hj d hd => hone j hj d (List.mem_cons_of_mem _ hd)) x hx
  | .oneHot p v :: ds, h, hl, hr, hone, x, hx => by
    have hl' : h.length = v + varsOf ds := hl
    have hlen : (h.take v).length = v := by rw [List.length_take]; omega
    rcases List.mem_cons.mp hx with rfl | hx
    · refine mle_zero_of _ _ (fun j hj => deltaStar_of_atMostOne h2 _ _ (fun k _ => ?_) hr.1 (fun k k' hk hk' h1 h3 => ?_))
      · show bitVal (b j (p + k)) = zero ∨ bitVal (b j (p + k)) = one
        cases b j (p + k)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rw [hlen] at hk hk'
        have nz : ∀ m, (bitVal (b j (p + m)) : R) ≠ zero → b j (p + m) = true := fun m hm => by
          cases hb : b j (p + m)
          · rw [hb] at hm; exact absurd rfl hm
          · rfl
        exact hone j hj _ List.mem_cons_self k k' hk hk' (nz k h1) (nz k' h3)
    · exact collSums_zero h2 b rj ds (h.drop v) (by rw [List.length_drop]; omega) hr.2
        (fun j hj d hd => hone j hj d (List.mem_cons_of_mem _ hd)) x hx

/-- **Completeness.** When every lane is `LaneOk`, the honest prover is accepted at every challenge whose
one-hot digits avoid the two roots of `1 + x + x^2`. -/
theorem binaryRouter_complete (h2 : Char2 R) (hfit : C.Fits) (n : Nat) (B : Nat → Bool)
    (hok : ∀ j, j < 2 ^ n → C.LaneOk R (C.lane B j)) (t : List R) (ht : t.length = C.challenges n)
    (hreg : DigitsRegular C.selectors ((t.drop (6 + n)).take (C.srcVars + C.routing.indexVars) |>.drop C.srcVars)) :
    C.accepts B n (honest C B n) t = true := by
  have hsv : C.srcVars = 6 + C.routing.sourceVars := rfl
  have ht' : t.length = (6 + n) + ((C.srcVars + C.routing.indexVars) + (oneHots C.selectors + n)) := ht
  apply holds_iff.mpr
  unfold Router.Accepts
  dsimp only
  have lro : (t.take 6).length = 6 := by rw [List.length_take]; omega
  have lrj : ((t.drop 6).take n).length = n := by rw [List.length_take, List.length_drop]; omega
  have lrr : ((t.drop (6 + n)).take (C.srcVars + C.routing.indexVars)).length = C.srcVars + C.routing.indexVars := by
    rw [List.length_take, List.length_drop]; omega
  have lz : (((t.drop (6 + n)).drop (C.srcVars + C.routing.indexVars)).drop (oneHots C.selectors)).length = n := by
    simp only [List.length_drop]; omega
  generalize t.take 6 = ro at lro ⊢
  generalize (t.drop 6).take n = rj at lrj ⊢
  generalize (t.drop (6 + n)).take (C.srcVars + C.routing.indexVars) = rr at lrr hreg ⊢
  generalize ((t.drop (6 + n)).drop (C.srcVars + C.routing.indexVars)).drop (oneHots C.selectors) = z at lz ⊢
  generalize ((t.drop (6 + n)).drop (C.srcVars + C.routing.indexVars)).take (oneHots C.selectors) = g
  have hclaims : C.Claims B (honest C B n) ro rj rr g z := by
    refine ⟨rfl, fun s _ => rfl, ?_⟩
    exact (selClaims_exist B C.posVars z C.selectors (rr.drop C.srcVars)).choose_spec.choose_spec
  refine ⟨⟨hreg, ?_, ?_⟩, hclaims⟩
  · have hout : (honest C B n : Prover R).output ro rj
        = cubeSum (twoTerms (routedTab C B rj C.srcVars) (tableTab C ro)) (C.srcVars + C.routing.indexVars) := by
      show tableAt B _ = _
      rw [output_true C hfit B _ _ lro, hsv, ← routed_ext C B]
      refine mle_congr _ (fun j hj => mle_congr _ (fun o ho => ?_))
      rw [lrj] at hj
      rw [lro] at ho
      exact (hok j hj).2 o ho
    rw [hout]
    show scRun (fun pref => roundPoly (foldTermsAll (twoTerms (routedTab C B rj C.srcVars) (tableTab C ro)) pref) _) _ _ _ _ = _
    rw [scRun_honest _ (twoTerms_valid _ _) 2 (twoTerms_deg _ _) rr _ lrr]
    have l0 : (rr.take C.srcVars).length = C.srcVars := by rw [List.length_take]; omega
    have l1 : ((rr.take C.srcVars).take 6).length = 6 := by rw [List.length_take]; omega
    have l2 : ((rr.take C.srcVars).drop 6).length = C.routing.sourceVars := by rw [List.length_drop]; omega
    have l3 : (rr.drop C.srcVars).length = C.routing.indexVars := by rw [List.length_drop]; omega
    have hW := mle_routedTab C B rj ((rr.take C.srcVars).take 6) ((rr.take C.srcVars).drop 6) (rr.drop C.srcVars) l1 (by rw [l3, hfit.digits])
    rw [l2, List.take_append_drop, List.take_append_drop] at hW
    rw [C.routing.eval_eq h2 _ _ _ lro (by rw [l0]; rfl) l3, List.take_append_drop, evalMle_eq, evalWith_two]
    show some (mul (mle (routedTab C B rj C.srcVars) rr) _) = some (mul (laneSum C B rj _ _ _) _)
    rw [← hW]
    rfl
  · rw [summand_true C h2 hfit B _ _ _ _ _ _ lrr (by rw [lrj, lz]) hclaims.2]
    have hw : (honest C B n : Prover R).routed ro rj rr = cubeSum (laneTerms (C.lane B) (eqTab rj)
        (fun j => srcAt C (C.lane B j) ((rr.take C.srcVars).take 6) ((rr.take C.srcVars).drop 6)) C.selectors (rr.drop C.srcVars) g) n := by
      have e := lane_cubeSum C B rj ((rr.take C.srcVars).take 6) ((rr.take C.srcVars).drop 6) (rr.drop C.srcVars) g
      rw [lrj, linComb_allZero _ _ _ (collSums_zero h2 _ _ _ _ (by rw [List.length_drop, hfit.digits]; omega) hreg
        (fun j hj d hd => (hok j (by rwa [lrj] at hj)).1 d hd))] at e
      exact e.symm
    rw [hw]
    exact scRun_honest _ (laneTerms_full _ _ _ _ _ _) _ (laneTerms_deg _ _ _ _ _ _) z n lz

/-- The same honest messages at an externally supplied point, with no output opening. -/
theorem binaryRouter_reduce_complete (h2 : Char2 R) (hfit : C.Fits) (n : Nat) (B : Nat → Bool)
    (hok : ∀ j, j < 2 ^ n → C.LaneOk R (C.lane B j)) (pre t : List R) (hp : pre.length = 6 + n)
    (ht : t.length = (C.srcVars + C.routing.indexVars) + (oneHots C.selectors + n))
    (hreg : DigitsRegular C.selectors ((t.take (C.srcVars + C.routing.indexVars)).drop C.srcVars)) :
    C.reduces B (honest C B n) pre t = true := by
  apply accepts_reduces C B n _ pre t hp
  apply binaryRouter_complete C h2 hfit n B hok
  · rw [List.length_append, hp, ht]; rfl
  · rwa [List.drop_left' hp]


/-- Only one-hot coordinates enter the cubic identity. Bit selectors
consume a coordinate but have no root restriction. -/
def checkDigits : List Selector → List R → Bool
  | [], _ => true
  | .oneHot _ v :: ds, h =>
    (h.take v).all (fun x => decide (cyc x ≠ zero)) && checkDigits ds (h.drop v)
  | .bit _ :: ds, h => checkDigits ds (h.drop 1)

theorem regular_of_checkDigits (ds : List Selector) (h : List R)
    (hok : checkDigits ds h = true) : DigitsRegular ds h := by
  induction ds generalizing h with
  | nil => trivial
  | cons d ds ih =>
    cases d with
    | bit _ => exact ih _ hok
    | oneHot _ v =>
      simp only [checkDigits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
      exact ⟨hok.1, ih _ hok.2⟩

theorem reduce_complete_checked (h2 : Char2 R) (hfit : C.Fits) (n : Nat) (B : Nat → Bool)
    (hok : ∀ j, j < 2 ^ n → C.LaneOk R (C.lane B j)) (pre t : List R) (hp : pre.length = 6 + n)
    (ht : t.length = (C.srcVars + C.routing.indexVars) + (oneHots C.selectors + n))
    (hr : checkDigits C.selectors ((t.take (C.srcVars + C.routing.indexVars)).drop C.srcVars) = true) :
    C.reduces B (honest C B n) pre t = true :=
  binaryRouter_reduce_complete C h2 hfit n B hok pre t hp ht (regular_of_checkDigits _ _ hr)

end Complete

/-! ## 13. The words -/

section Words

/-- The lane's word `w`. -/
def wordAt (b : Nat → Bool) (w : Nat) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map (fun i => b (64 * w + i)))).cast (by simp)

theorem wordAt_getLsbD (b : Nat → Bool) (w i : Nat) (hi : i < 64) : (wordAt b w).getLsbD i = b (64 * w + i) := by
  unfold wordAt
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD, hi]

/-- The lane's selector words name the routing `h`: each one-hot field is the indicator of its digit,
each single bit is its digit. -/
def Names (b : Nat → Bool) : List Selector → Nat → Prop
  | [], _ => True
  | .oneHot p v :: ds, h => (∀ u, u < 2 ^ v → b (p + u) = decide (u = h % 2 ^ v)) ∧ Names b ds (h / 2 ^ v)
  | .bit p :: ds, h => b p = decide (h % 2 = 1) ∧ Names b ds (h / 2)

theorem selected_of_names (b : Nat → Bool) : ∀ (ds : List Selector) (h₀ : Nat), h₀ < 2 ^ varsOf ds → Names b ds h₀ →
    ∀ h, h < 2 ^ varsOf ds → selected b ds h = decide (h = h₀)
  | [], h₀, h0, _, h, hh => by
    have e1 : h₀ = 0 := by simpa [varsOf] using h0
    have e2 : h = 0 := by simpa [varsOf] using hh
    subst e1 e2; rfl
  | .oneHot p v :: ds, h₀, h0, hn, h, hh => by
    have hp : 2 ^ varsOf (.oneHot p v :: ds) = 2 ^ v * 2 ^ varsOf ds := Nat.pow_add 2 v _
    rw [hp] at h0 hh
    have ih := selected_of_names b ds (h₀ / 2 ^ v) (Nat.div_lt_of_lt_mul h0) hn.2 (h / 2 ^ v) (Nat.div_lt_of_lt_mul hh)
    show (b (p + h % 2 ^ v) && selected b ds (h / 2 ^ v)) = _
    rw [hn.1 _ (Nat.mod_lt _ (Nat.two_pow_pos v)), ih, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h3⟩
      rw [← Nat.div_add_mod h (2 ^ v), ← Nat.div_add_mod h₀ (2 ^ v), h1, h3]
    · rintro rfl; exact ⟨rfl, rfl⟩
  | .bit p :: ds, h₀, h0, hn, h, hh => by
    have hp : 2 ^ varsOf (.bit p :: ds) = 2 * 2 ^ varsOf ds := by show 2 ^ (1 + _) = _; rw [Nat.pow_add]
    rw [hp] at h0 hh
    have ih := selected_of_names b ds (h₀ / 2) (Nat.div_lt_of_lt_mul h0) hn.2 (h / 2) (Nat.div_lt_of_lt_mul hh)
    show ((if h % 2 ^ 1 % 2 = 1 then b p else !b p) && selected b ds (h / 2 ^ 1)) = _
    rw [Nat.pow_one, ih, hn.1, Nat.mod_mod, Bool.eq_iff_iff]
    by_cases h1 : h % 2 = 1 <;> by_cases h3 : h₀ % 2 = 1 <;> simp [h1, h3] <;> omega

theorem atMostOne_of_names (b : Nat → Bool) : ∀ (ds : List Selector) (h : Nat), Names b ds h → ∀ d, d ∈ ds → d.AtMostOne b
  | [], _, _, _, hd => absurd hd List.not_mem_nil
  | .bit p :: ds, h, hn, d, hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · trivial
    · exact atMostOne_of_names b ds _ hn.2 d hd
  | .oneHot p v :: ds, h, hn, d, hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · intro k k' hk hk' h1 h3
      rw [hn.1 k hk] at h1
      rw [hn.1 k' hk'] at h3
      exact (of_decide_eq_true h1).trans (of_decide_eq_true h3).symm
    · exact atMostOne_of_names b ds _ hn.2 d hd

section Ring
variable {R : Type} [LawfulCommRing R]

theorem routed_congr (Rt : Nat → Nat → Nat → Bool) (U H : Nat) (X X' : Nat → Bool) (Q : Nat → R) (o : Nat) (h : ∀ u, u < U → X u = X' u) :
    routed Rt U H X Q o = routed Rt U H X' Q o :=
  sumTo_congr _ (fun _ _ => sumTo_congr _ (fun u hu => by rw [h u hu]))

end Ring

variable {R : Type} [LawfulField R] (C : Router)

theorem bitVal_injective {b b' : Bool} (h : (bitVal b : R) = bitVal b') : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd h LawfulIntegralDomain.zero_ne_one
  · exact absurd h.symm LawfulIntegralDomain.zero_ne_one
  · rfl

theorem word_iff (b : Nat → Bool) (w : Nat) (x : BitVec 64) :
    (∀ o, o < 64 → (bitVal (b (64 * w + o)) : R) = bitVal (x.getLsbD o)) ↔ wordAt b w = x := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro o ho
    rw [wordAt_getLsbD b w o ho]
    exact bitVal_injective (h o ho)
  · rintro rfl o ho
    rw [wordAt_getLsbD b w o ho]

/-- **A lane that names a shift is `LaneOk` exactly when its output word is the shifted source.** -/
theorem laneOk_shift (hfit : C.Fits) (hr : C.routing = .shift64) (b : Nat → Bool) (k : ShiftKind) (s : Nat) (hs : s < 64)
    (hn : Names b C.selectors (s + 64 * k.code)) :
    C.LaneOk R b ↔ wordAt b C.output = k.apply (wordAt b (C.sources.getD 0 0)) s := by
  have hq : varsOf C.selectors = 8 := by rw [hfit.digits, hr]; rfl
  have hlt : s + 64 * k.code < 2 ^ varsOf C.selectors := by rw [hq]; cases k <;> simp only [ShiftKind.code] <;> omega
  have hsel := selected_of_names b C.selectors _ hlt hn
  rw [hq] at hsel
  have hroute : ∀ o, o < 64 → routed C.routing.table (2 ^ (6 + C.routing.sourceVars)) (2 ^ C.routing.indexVars) (C.srcBit b)
      (fun h => (bitVal (selected b C.selectors h) : R)) o = bitVal ((k.apply (wordAt b (C.sources.getD 0 0)) s).getLsbD o) := by
    intro o ho
    rw [hr]
    refine (routed_congr shiftR 64 256 _ (wordAt b (C.sources.getD 0 0)).getLsbD _ o (fun u hu => ?_)).trans
      (shift64_routing_exact k _ s o hs ho _ (fun h hh => by rw [hsel h hh]))
    rw [wordAt_getLsbD _ _ _ hu]
    unfold Router.srcBit
    rw [Nat.div_eq_of_lt hu, Nat.mod_eq_of_lt hu]
  rw [← word_iff (R := R)]
  exact ⟨fun h o ho => (h.2 o ho).trans (hroute o ho), fun h => ⟨atMostOne_of_names b _ _ hn, fun o ho => (h o ho).trans (hroute o ho).symm⟩⟩

theorem laneOk_shift32 (hfit : C.Fits) (hr : C.routing = .shift32) (b : Nat → Bool) (k : ShiftKind) (s : Nat) (hs : s < 32)
    (hn : Names b C.selectors (s + 32 * k.code)) :
    C.LaneOk R b ↔ wordAt b C.output = k.apply32 (wordAt b (C.sources.getD 0 0)) s := by
  have hq : varsOf C.selectors = 7 := by rw [hfit.digits, hr]; rfl
  have hlt : s + 32 * k.code < 2 ^ varsOf C.selectors := by rw [hq]; cases k <;> simp only [ShiftKind.code] <;> omega
  have hsel := selected_of_names b C.selectors _ hlt hn
  rw [hq] at hsel
  have hroute : ∀ o, o < 64 → routed C.routing.table (2 ^ (6 + C.routing.sourceVars)) (2 ^ C.routing.indexVars) (C.srcBit b)
      (fun h => (bitVal (selected b C.selectors h) : R)) o = bitVal ((k.apply32 (wordAt b (C.sources.getD 0 0)) s).getLsbD o) := by
    intro o ho
    rw [hr]
    refine (routed_congr shiftR32 64 128 _ (wordAt b (C.sources.getD 0 0)).getLsbD _ o (fun u hu => ?_)).trans
      (shift32_routing_exact k _ s o hs ho _ (fun h hh => by rw [hsel h hh]))
    rw [wordAt_getLsbD _ _ _ hu]
    unfold Router.srcBit
    rw [Nat.div_eq_of_lt hu, Nat.mod_eq_of_lt hu]
  rw [← word_iff (R := R)]
  exact ⟨fun h o ho => (h.2 o ho).trans (hroute o ho), fun h => ⟨atMostOne_of_names b _ _ hn, fun o ho => (h o ho).trans (hroute o ho).symm⟩⟩

/-- **A lane that names a store is `LaneOk` exactly when its output word is `old ^ new`.** -/
theorem laneOk_store (h2 : Char2 R) (hfit : C.Fits) (hr : C.routing = .store64) (b : Nat → Bool) (log offset : Nat) (hlog : log < 4)
    (hin : offset + 2 ^ log ≤ 8) (hn : Names b C.selectors (log + 4 * offset)) :
    C.LaneOk R b ↔ wordAt b C.output = wordAt b (C.sources.getD 0 0)
      ^^^ storeWord (wordAt b (C.sources.getD 0 0)) (wordAt b (C.sources.getD 1 0)) (2 ^ log) offset := by
  have hq : varsOf C.selectors = 5 := by rw [hfit.digits, hr]; rfl
  have hpos : 0 < 2 ^ log := Nat.two_pow_pos log
  have hsel := selected_of_names b C.selectors _ (by rw [hq]; omega) hn
  rw [hq] at hsel
  have hroute : ∀ o, o < 64 → routed C.routing.table (2 ^ (6 + C.routing.sourceVars)) (2 ^ C.routing.indexVars) (C.srcBit b)
      (fun h => (bitVal (selected b C.selectors h) : R)) o = bitVal ((wordAt b (C.sources.getD 0 0)
        ^^^ storeWord (wordAt b (C.sources.getD 0 0)) (wordAt b (C.sources.getD 1 0)) (2 ^ log) offset).getLsbD o) := by
    intro o ho
    rw [hr]
    refine (routed_congr storeR 128 32 _ (storeSource (wordAt b (C.sources.getD 0 0)) (wordAt b (C.sources.getD 1 0))) _ o (fun u hu => ?_)).trans
      (subwordStore_xor_increment_exact h2 _ _ log offset o hlog hin ho _ (fun h hh => by rw [hsel h hh]))
    unfold Router.srcBit storeSource
    by_cases h : u < 64
    · rw [ite_eq_left h, wordAt_getLsbD _ _ _ h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · rw [ite_eq_right h, wordAt_getLsbD _ _ _ (by omega), show u / 64 = 1 by omega, show u % 64 = u - 64 by omega]
  rw [← word_iff (R := R)]
  exact ⟨fun h o ho => (h.2 o ho).trans (hroute o ho), fun h => ⟨atMostOne_of_names b _ _ hn, fun o ho => (h o ho).trans (hroute o ho).symm⟩⟩

end Words

/-! ## 14. The tiers' fields -/

section Tiers

open Dsig.BinField


/-- **Soundness at a tier's challenge field**, challenges drawn from all of it; the verifier refuses the
roots of `1 + x + x^2`. -/
theorem binaryRouter_sound_field (F : ChallengeField) [DecidableEq F.E] (C : Router) (hfit : C.Fits) (n : Nat) (B : Nat → Bool)
    (hbad : ∃ j, j < 2 ^ n ∧ ¬ C.LaneOk F.E (C.lane B j)) (P : Prover F.E) :
    ((tuples F.elems (C.challenges n)).filter (C.accepts B n P)).length * 2 ^ F.bits
      ≤ C.error n * (2 ^ F.bits) ^ C.challenges n := by
  have h := binaryRouter_sound C F.char2 hfit F.elems F.nodup_elems n B hbad P
  rwa [F.length_elems] at h

/-- A lane that names a shift of its source and holds another output word is accepted with probability
at most `error n / 2^bits`. -/
theorem binaryRouter_sound_shift (F : ChallengeField) [DecidableEq F.E] (C : Router) (hfit : C.Fits) (hr : C.routing = .shift64)
    (n : Nat) (B : Nat → Bool) (j : Nat) (hj : j < 2 ^ n) (k : ShiftKind) (s : Nat) (hs : s < 64)
    (hn : Names (C.lane B j) C.selectors (s + 64 * k.code))
    (hbad : wordAt (C.lane B j) C.output ≠ k.apply (wordAt (C.lane B j) (C.sources.getD 0 0)) s) (P : Prover F.E) :
    ((tuples F.elems (C.challenges n)).filter (C.accepts B n P)).length * 2 ^ F.bits
      ≤ C.error n * (2 ^ F.bits) ^ C.challenges n :=
  binaryRouter_sound_field F C hfit n B ⟨j, hj, fun h => hbad ((laneOk_shift C hfit hr _ k s hs hn).mp h)⟩ P

theorem binaryRouter_sound_shift32 (F : ChallengeField) [DecidableEq F.E] (C : Router) (hfit : C.Fits) (hr : C.routing = .shift32)
    (n : Nat) (B : Nat → Bool) (j : Nat) (hj : j < 2 ^ n) (k : ShiftKind) (s : Nat) (hs : s < 32)
    (hn : Names (C.lane B j) C.selectors (s + 32 * k.code))
    (hbad : wordAt (C.lane B j) C.output ≠ k.apply32 (wordAt (C.lane B j) (C.sources.getD 0 0)) s) (P : Prover F.E) :
    ((tuples F.elems (C.challenges n)).filter (C.accepts B n P)).length * 2 ^ F.bits
      ≤ C.error n * (2 ^ F.bits) ^ C.challenges n :=
  binaryRouter_sound_field F C hfit n B ⟨j, hj, fun h => hbad ((laneOk_shift32 C hfit hr _ k s hs hn).mp h)⟩ P

/-- The same for a store: the output has to be `old ^ new`. -/
theorem binaryRouter_sound_store (F : ChallengeField) [DecidableEq F.E] (C : Router) (hfit : C.Fits) (hr : C.routing = .store64)
    (n : Nat) (B : Nat → Bool) (j : Nat) (hj : j < 2 ^ n) (log offset : Nat) (hlog : log < 4) (hin : offset + 2 ^ log ≤ 8)
    (hn : Names (C.lane B j) C.selectors (log + 4 * offset))
    (hbad : wordAt (C.lane B j) C.output ≠ wordAt (C.lane B j) (C.sources.getD 0 0)
      ^^^ storeWord (wordAt (C.lane B j) (C.sources.getD 0 0)) (wordAt (C.lane B j) (C.sources.getD 1 0)) (2 ^ log) offset) (P : Prover F.E) :
    ((tuples F.elems (C.challenges n)).filter (C.accepts B n P)).length * 2 ^ F.bits
      ≤ C.error n * (2 ^ F.bits) ^ C.challenges n :=
  binaryRouter_sound_field F C hfit n B ⟨j, hj, fun h => hbad ((laneOk_store C F.char2 hfit hr _ log offset hlog hin hn).mp h)⟩ P

/-- Below `2^40` lanes and with at most eight digits the numerator is under `2^9`. -/
theorem error_lt (C : Router) (n : Nat) (hn : n ≤ 40) (hd : C.selectors.length ≤ 8) : C.error n < 2 ^ 9 := by
  have h1 : laneDegree C.selectors ≤ 10 := by unfold laneDegree; split <;> omega
  have h2 : laneDegree C.selectors * n ≤ 10 * 40 := Nat.mul_le_mul h1 hn
  have h3 : C.srcVars + C.routing.indexVars ≤ 14 := by unfold Router.srcVars; cases C.routing <;> decide
  unfold Router.error; omega

end Tiers

/-! ## 15. Lanes the router refuses -/

section LaneTeeth

open Dsig.Crypto.RmfeBinExt320

local instance : LawfulCommRing Bool := boolRing

/-- The Rust tests' shift router: lanes of eight words, output 0, source 1, two one-hot fields of eight
for the amount and one of four for the kind in word 4. -/
def shiftRouter : Router := ⟨.shift64, 9, 0, [1], [.oneHot 256 3, .oneHot 264 3, .oneHot 272 2]⟩

/-- Its store router: width one-hot in word 4, offset in the low bits of word 3. -/
def storeRouter : Router := ⟨.store64, 9, 0, [1, 2], [.oneHot 256 2, .bit 192, .bit 193, .bit 194]⟩

theorem shiftRouter_fits : shiftRouter.Fits where
  output := by decide
  sources := by decide
  digits := rfl
  oneHot := by intro p v h; simp [shiftRouter] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  bit := by intro p h; simp [shiftRouter] at h

theorem storeRouter_fits : storeRouter.Fits where
  output := by decide
  sources := by decide
  digits := rfl
  oneHot := by intro p v h; simp [storeRouter] at h; rcases h with ⟨rfl, rfl⟩; decide
  bit := by intro p h; simp [storeRouter] at h; rcases h with rfl | rfl | rfl <;> decide

/-- Two bytecode fields for the routing index, low four bits first. -/
def shiftRouter64 : Router := ⟨.shift64, 9, 0, [1], [.oneHot 256 4, .oneHot 272 4]⟩
def shiftRouter32 : Router := ⟨.shift32, 9, 0, [1], [.oneHot 256 4, .oneHot 272 3]⟩
abbrev subwordStoreIncRouter64 := storeRouter

theorem shiftRouter64_fits : shiftRouter64.Fits where
  output := by decide
  sources := by decide
  digits := rfl
  oneHot := by intro p v h; simp [shiftRouter64] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  bit := by intro p h; simp [shiftRouter64] at h

theorem shiftRouter32_fits : shiftRouter32.Fits where
  output := by decide
  sources := by decide
  digits := rfl
  oneHot := by intro p v h; simp [shiftRouter32] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  bit := by intro p h; simp [shiftRouter32] at h

/-- A lane of eight words. -/
def laneOf (ws : List Nat) (p : Nat) : Bool := (ws.getD (p / 64) 0).testBit (p % 64)

/-- `x >> 9` arithmetic, for a negative `x`: amount fields `{1}`, `{1}`, kind `{2}`. -/
def sraLane (out : Nat) : Nat → Bool := laneOf [out, 0x8000000000000000, 0, 0, 2 + 2 ^ 8 * 2 + 2 ^ 16 * 4]

theorem sraLane_names (out : Nat) (h : out = 0xFFC0000000000000 ∨ out = 0x0040000000000000) :
    Names (sraLane out) shiftRouter.selectors (9 + 64 * ShiftKind.arithmeticRight.code) := by
  rcases h with rfl | rfl <;> refine ⟨?_, ?_, ?_, trivial⟩ <;> decide

/-- The sign-filled word is accepted by the statement. -/
theorem sraLane_ok : shiftRouter.LaneOk F2_5 (sraLane 0xFFC0000000000000) :=
  (laneOk_shift shiftRouter shiftRouter_fits rfl _ .arithmeticRight 9 (by decide) (sraLane_names _ (.inl rfl))).mpr (by kernel_decide)

/-- The zero-filled word is not: the soundness bound applies to it. -/
#tooth tooth_zero_filled_sra_refused : ¬ shiftRouter.LaneOk F2_5 (sraLane 0x0040000000000000) := fun h =>
  absurd ((laneOk_shift shiftRouter shiftRouter_fits rfl _ .arithmeticRight 9 (by decide) (sraLane_names _ (.inr rfl))).mp h) (by kernel_decide)

/-- `x = 3` with the amounts 0 and 1 both set, and the output `x ^ (x << 1) = 5` they route to. -/
def twoShiftLane : Nat → Bool := laneOf [5, 3, 0, 0, 3 + 2 ^ 8 + 2 ^ 16]

/-- The routing identity holds on the bit where `5` differs from both shifts of `3`; the collision term of
the amount's field is what refuses the lane. -/
#tooth tooth_two_shift_sum_refused :
    (routed shiftR 64 256 (shiftRouter.srcBit twoShiftLane) (selected twoShiftLane shiftRouter.selectors) 1
        = (shiftRouter.outBit twoShiftLane 1 : Bool))
      ∧ deltaStar (fun u => (bitVal (twoShiftLane (256 + u)) : F2_5)) [F2_5.Y, sq F2_5.Y, sq (sq F2_5.Y)] ≠ zero
      ∧ ¬ shiftRouter.LaneOk F2_5 twoShiftLane :=
  ⟨by kernel_decide, by kernel_decide, fun h =>
    absurd (h.1 (.oneHot 256 3) (by simp [shiftRouter]) 0 1 (by decide) (by decide) (by decide) (by decide)) (by decide)⟩

/-- A halfword store of `0xDDDD` at byte 4 whose increment also changes byte 6. -/
#tooth tooth_store_outside_its_bytes_refused :
    ¬ storeRouter.LaneOk F2_5 (laneOf [0x00FFFFFF00000000, 0x1111222233334444, 0xAAAABBBBCCCCDDDD, 4, 2]) := fun h =>
  absurd ((laneOk_store storeRouter (by decide) storeRouter_fits rfl _ 1 4 (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide, trivial⟩).mp h) (by kernel_decide)

end LaneTeeth

/-! ## 16. The verifier's arithmetic tape

The three circuits specialize the same definitions used by `Routing.eval` to symbolic
inputs. `template_eq` checks that specialization, including the order and number of slots.
The emitter shares repeated subexpressions and symbolically replays the result before
writing it. `validated_eq` transfers that check to any characteristic-two challenge field.
-/

namespace Tape

inductive Expr where
  | input (i : Nat)
  | plus (a b : Expr)
  | times (a b : Expr)
  | minus (a b : Expr)
  deriving DecidableEq

instance : CommRingOps Expr where
  zero := .input 0
  one := .input 1
  add := .plus
  mul := .times
  neg a := .minus (.input 0) a
  sub := .minus

def indicator : List Expr → Nat → Expr
  | [], _ => one
  | r :: rs, x => mul (if x % 2 = 1 then r else sub one r) (indicator rs (x / 2))

def equal : List Expr → List Expr → Expr
  | a :: as, b :: bs => mul (add (mul a b) (mul (sub one a) (sub one b))) (equal as bs)
  | _, _ => one

def sum (f : Nat → Expr) : Nat → Expr
  | 0 => zero
  | n + 1 => add (sum f n) (f n)

/-- Slots 0 and 1 are constants. The next slots hold `o ++ u ++ h`. -/
def inputCount (ρ : Routing) : Nat := 2 + 6 + (6 + ρ.sourceVars) + ρ.indexVars

def template (ρ : Routing) : Expr :=
  let inputs (start n : Nat) := (List.range n).map (fun i => Expr.input (start + i))
  let o := inputs 2 6
  let u := inputs 8 (6 + ρ.sourceVars)
  let h := inputs (14 + ρ.sourceVars) ρ.indexVars
  match ρ with
  | .shift64 => shiftBy indicator 6 o u h
  | .shift32 => shiftLow indicator o u h
  | .store64 => storeBy indicator equal sum o u h

variable {F : Type} [LawfulField F]

def denote (xs : List F) : Expr → F
  | .input i => xs.getD i zero
  | .plus a b => add (denote xs a) (denote xs b)
  | .times a b => mul (denote xs a) (denote xs b)
  | .minus a b => sub (denote xs a) (denote xs b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem template_eq (h2 : Char2 F) (ρ : Routing) (o u h : List F)
    (ho : o.length = 6) (hu : u.length = 6 + ρ.sourceVars) (hh : h.length = ρ.indexVars) :
    denote (zero :: one :: (o ++ u ++ h)) (template ρ) =
      tableExt ρ.table (6 + ρ.sourceVars) o (u ++ h) := by
  rw [← Routing.eval_eq h2 ρ o u h ho hu hh]
  match ρ, o, u, h, ho, hu, hh with
  | .shift64, [_,_,_,_,_,_], [_,_,_,_,_,_], [_,_,_,_,_,_,_,_], _, _, _ => rfl
  | .shift32, [_,_,_,_,_,_], [_,_,_,_,_,_], [_,_,_,_,_,_,_], _, _, _ => rfl
  | .store64, [_,_,_,_,_,_], [_,_,_,_,_,_,_], [_,_,_,_,_], _, _, _ => rfl

def lower : Expr → Expr
  | .input i => .input i
  | .times a b => .times (lower a) (lower b)
  | .plus a b | .minus a b => .plus (lower a) (lower b)

theorem lower_eq (h2 : Char2 F) (xs : List F) (e : Expr) : denote xs (lower e) = denote xs e := by
  induction e <;> simp [lower, denote, *, sub_char2 h2]

structure Instr where
  product : Bool
  lhs : Nat
  rhs : Nat
  deriving DecidableEq

def replay {R : Type} [CommRingOps R] : List Instr → List R → R
  | [], regs => regs.getLastD zero
  | i :: is, regs =>
    let op := if i.product then mul else add
    replay is (regs ++ [op (regs.getD i.lhs zero) (regs.getD i.rhs zero)])

abbrev validated (ρ : Routing) (code : List Instr) : Prop :=
  replay code ((List.range (inputCount ρ)).map Expr.input) = lower (template ρ)

private theorem getD_denote (xs : List F) (hz : xs.getD 0 zero = zero) (regs : List Expr) (i : Nat) :
    (regs.map (denote xs)).getD i zero = denote xs (regs.getD i zero) := by
  simp only [List.getD, List.getElem?_map]
  cases regs[i]? <;> simp [show denote xs zero = zero from hz]

theorem replay_denote (xs : List F) (hz : xs.getD 0 zero = zero) (code : List Instr) (regs : List Expr) :
    replay code (regs.map (denote xs)) = denote xs (replay code regs) := by
  induction code generalizing regs with
  | nil =>
    simp only [replay, List.getLastD_eq_getLast?, List.getLast?_map]
    cases regs.getLast? <;> simp [show denote xs zero = zero from hz]
  | cons i is ih =>
    rw [replay, replay, ← ih, List.map_append, List.map_singleton, getD_denote xs hz, getD_denote xs hz]
    cases he : i.product <;> rfl

private theorem input_slots (xs : List F) :
    ((List.range xs.length).map Expr.input).map (denote xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp [denote, List.getD, hi]

theorem validated_eq (h2 : Char2 F) (ρ : Routing) (code : List Instr) (ok : validated ρ code)
    (o u h : List F) (ho : o.length = 6) (hu : u.length = 6 + ρ.sourceVars) (hh : h.length = ρ.indexVars) :
    replay code (zero :: one :: (o ++ u ++ h)) = tableExt ρ.table (6 + ρ.sourceVars) o (u ++ h) := by
  let xs : List F := zero :: one :: (o ++ u ++ h)
  have len : xs.length = inputCount ρ := by simp [xs, ho, hu, hh, inputCount]; omega
  have eq := replay_denote xs rfl code ((List.range (inputCount ρ)).map Expr.input)
  unfold validated at ok
  rw [ok, lower_eq h2, ← len, input_slots] at eq
  exact eq.trans (template_eq h2 ρ o u h ho hu hh)

#assert_std_axioms template_eq validated_eq

end Tape

#assert_std_axioms binaryRouter_reduce_complete binaryRouter_reduce_sound
#assert_std_axioms shift32_routing_exact laneOk_shift32 shiftRouter32_fits shiftRouter64_fits
  storeRouter_fits binaryRouter_sound_shift32
#assert_std_axioms shiftEval_eq shiftLow_eq storeEval_eq binaryRouter_sound binaryRouter_complete laneOk_shift laneOk_store
  binaryRouter_sound_field binaryRouter_sound_shift binaryRouter_sound_store error_lt sraLane_ok
  tooth_zero_filled_sra_refused tooth_two_shift_sum_refused tooth_store_outside_its_bytes_refused

end Dsig.Piop.Router
