import PanZk.Compile.TwistRam
import Dsig.Tooth

/-! # Verified subword memory operations (`LoadByte`, `StoreByte`, `Load32`, `Store32`)

`FExp` and `FStmt` in `Frag.lean` model 64-bit word loads and stores only (and downstream modules
pattern-match exhaustively on their constructors). This module defines the extended subword
fragment `SExp` / `SStmt` adding `loadByte`, `load32`, `storeByte`, and `store32`, and compiles
it directly into `FStmt` using bit-shifts, masks, and 4-byte alignment guards.

Because the target is plain `FStmt`, subword programs inherit both:
* the full `fragRegion` → `compileRegion` → `CanonicalDescriptor` pipeline (`subword_sound`), AND
* the `O(1)` Twist-RAM event pipeline in `TwistRam.lean` (`subword_twist_sound`).

Both little-endian (`be = false`) and big-endian (`be = true`) semantics are proved bit-exact
against `PanZk.Pancake.memLoadByte`, `memStoreByte`, `memLoad32`, and `memStore32`. -/

namespace PanZk.Compile.Subword

open PanZk.Pancake
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld
open Dsig.Compiler.RegionDescriptor hiding boolWord

set_option autoImplicit false

/-! ## Bit-level 64-bit word operations for subword loads and stores -/

/-- `0xFFFFFFFFFFFFFFF8#64`: clears the low 3 bits to align a byte address to its 8-byte word. -/
def alignMask : Word := BitVec.ofNat 64 (2 ^ 64 - 8)

/-- Byte shift count for byte offset `k ∈ 0..7` under endianness `be`. -/
def byteShift (be : Bool) (k : Nat) : Nat :=
  8 * (if be then 7 - k else k)

/-- Bitmask clearing the 8 bits at `byteShift be k`. -/
def clearByteMask (be : Bool) (k : Nat) : Word :=
  BitVec.ofNat 64 (2 ^ 64 - 1 - (0xff <<< byteShift be k))

/-- All-ones (`0xFFFFFFFFFFFFFFFF`) if `a == k`, else `0`. -/
def eqMask (a k : Word) : Word :=
  0#64 - boolWord (wordCmp .Equal a k)

/-- Pure 64-bit word extraction of byte at `addr` from aligned word `w` under endianness `be`. -/
def extractByteWord (be : Bool) (addr w : Word) : Word :=
  let off := addr &&& 7#64
  let lane (k : Nat) : Word := ((w >>> byteShift be k) &&& 0xff#64) &&& eqMask off (BitVec.ofNat 64 k)
  lane 0 ||| lane 1 ||| lane 2 ||| lane 3 ||| lane 4 ||| lane 5 ||| lane 6 ||| lane 7

/-- Pure 64-bit word patch updating byte at `addr` in aligned word `w` with low 8 bits of `val`. -/
def patchByteWord (be : Bool) (addr val w : Word) : Word :=
  let off := addr &&& 7#64
  let b := val &&& 0xff#64
  let lane (k : Nat) : Word :=
    ((w &&& clearByteMask be k) ||| (b <<< byteShift be k)) &&& eqMask off (BitVec.ofNat 64 k)
  lane 0 ||| lane 1 ||| lane 2 ||| lane 3 ||| lane 4 ||| lane 5 ||| lane 6 ||| lane 7

/-- Pure 64-bit word extraction of 32-bit halfword at 4-byte-aligned `addr` from aligned word `w`. -/
def extract32Word (be : Bool) (addr w : Word) : Word :=
  let isOff0 := eqMask (addr &&& 4#64) 0#64
  let isOff4 := eqMask (addr &&& 4#64) 4#64
  let lo := w &&& 0xffffffff#64
  let hi := w >>> 32
  if be then (hi &&& isOff0) ||| (lo &&& isOff4)
  else (lo &&& isOff0) ||| (hi &&& isOff4)

/-- Pure 64-bit word patch updating 32-bit halfword at 4-byte-aligned `addr` in aligned word `w`. -/
def patch32Word (be : Bool) (addr val w : Word) : Word :=
  let isOff0 := eqMask (addr &&& 4#64) 0#64
  let isOff4 := eqMask (addr &&& 4#64) 4#64
  let v32 := val &&& 0xffffffff#64
  let putLo := (w &&& 0xffffffff00000000#64) ||| v32
  let putHi := (w &&& 0x00000000ffffffff#64) ||| (v32 <<< 32)
  if be then (putHi &&& isOff0) ||| (putLo &&& isOff4)
  else (putLo &&& isOff0) ||| (putHi &&& isOff4)

/-! ## Bit-exact proofs against `PanZk.Pancake.Machine` -/

theorem byteAlign_eq_and (addr : Word) : byteAlign addr = addr &&& alignMask := by
  unfold byteAlign alignMask
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  have hlt : addr.toNat < 2 ^ 64 := addr.isLt
  have hdivLt : addr.toNat / 8 * 8 < 2 ^ 64 := by omega
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdivLt,
    show (2 ^ 64 - 8) % 2 ^ 64 = 2 ^ 64 - 8 by decide, Nat.testBit_and]
  by_cases hi : i < 64
  · by_cases h3 : i < 3
    · have hm : (2 ^ 64 - 8).testBit i = false := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
      have hl : (addr.toNat / 8 * 8).testBit i = false := by
        have hdiv : addr.toNat / 8 * 8 = (addr.toNat / 8) <<< 3 := by rw [Nat.shiftLeft_eq]
        rw [hdiv, Nat.testBit_shiftLeft]
        simp [show ¬ (3 ≤ i) by omega]
      rw [hm, hl, Bool.and_false]
    · have hm : (2 ^ 64 - 8).testBit i = true := by
        have h1 : 2 ^ 64 - 8 = ((2 ^ 61 - 1) <<< 3) := by decide
        rw [h1, Nat.testBit_shiftLeft, decide_eq_true (by omega)]
        simp only [Bool.true_and]
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      have hl : (addr.toNat / 8 * 8).testBit i = addr.toNat.testBit i := by
        have hdiv : addr.toNat / 8 * 8 = (addr.toNat >>> 3) <<< 3 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        rw [hdiv, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
          Nat.testBit_shiftRight, show 3 + (i - 3) = i by omega]
      rw [hm, hl, Bool.and_true]
  · have h1 : (addr.toNat / 8 * 8).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hdivLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : addr.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2, Bool.false_and]

private theorem and_seven_eq (addr : Word) : addr &&& 7#64 = BitVec.ofNat 64 (addr.toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have : addr.toNat % 8 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]
  simpa [show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 by decide] using Nat.and_two_pow_sub_one_eq_mod addr.toNat 3

private theorem and_four_eq (addr : Word) (h4 : addr.toNat % 4 = 0) :
    addr &&& 4#64 = BitVec.ofNat 64 (addr.toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hlt : addr.toNat % 8 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, show (4 : Nat) % 2 ^ 64 = 4 by decide]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k = 2
  · subst hk
    rw [show (4 : Nat).testBit 2 = true by decide, Bool.and_true,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have : addr.toNat / 2 ^ 2 % 2 = (addr.toNat % 8) / 2 ^ 2 % 2 := by omega
    rw [this]
  · have h4k : (4 : Nat).testBit k = false := by
      rcases (show k = 0 ∨ k = 1 ∨ k ≥ 3 by omega) with rfl | rfl | h3
      · decide
      · decide
      · rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h3
        rw [Nat.div_eq_of_lt (by omega)]; decide
    have hm8 : (addr.toNat % 8).testBit k = false := by
      rcases (show k = 0 ∨ k = 1 ∨ k ≥ 3 by omega) with rfl | rfl | h3
      · rw [Nat.testBit_eq_decide_div_mod_eq]
        rw [show (addr.toNat % 8) / 2 ^ 0 % 2 = 0 by omega]; decide
      · rw [Nat.testBit_eq_decide_div_mod_eq]
        rw [show (addr.toNat % 8) / 2 ^ 1 % 2 = 0 by omega]; decide
      · rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h3
        rw [Nat.div_eq_of_lt (by omega)]; decide
    rw [h4k, Bool.and_false, hm8]

private theorem and_three_eq_zero_iff (addr : Word) :
    (addr &&& 3#64 = 0#64) ↔ addr.toNat % 4 = 0 := by
  constructor <;> intro h
  · have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at this
    rw [show (3 : Nat) % 2 ^ 64 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at this
    exact this
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (3 : Nat) % 2 ^ 64 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, h]

private theorem eqMask_self (k : Word) : eqMask k k = BitVec.ofNat 64 (2 ^ 64 - 1) := by
  simp [eqMask, wordCmp, boolWord]

private theorem eqMask_ne {a k : Word} (h : a ≠ k) : eqMask a k = 0#64 := by
  have hb : (a == k) = false := by simpa using h
  simp [eqMask, wordCmp, hb, boolWord]

private theorem eqMask_ofNat (a b : Nat) (ha : a < 8) (hb : b < 8) :
    eqMask (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      if a = b then BitVec.ofNat 64 (2 ^ 64 - 1) else 0#64 := by
  by_cases h : a = b
  · subst h; simp [eqMask_self]
  · simp only [h, ↓reduceIte]
    apply eqMask_ne
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)] at this
    exact h this

private theorem extractByte_lane_eq (w : Word) (sh : Nat) :
    (w >>> sh) &&& 0xff#64 = BitVec.ofNat 64 (BitVec.ofNat 8 (w.toNat >>> sh)).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [show (0xff : Nat) % 2 ^ 64 = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have h1 : (w.toNat >>> sh) % 2 ^ 8 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1]

theorem extractByteWord_eq_getByte (be : Bool) (addr w : Word) :
    extractByteWord be addr w = BitVec.ofNat 64 (getByte addr w be).toNat := by
  unfold extractByteWord getByte byteIndex
  rw [and_seven_eq]
  have hmod : addr.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize hk : addr.toNat % 8 = k at hmod ⊢
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [eqMask, wordCmp, boolWord,
      show BitVec.ofNat 64 0 = 0#64 from rfl,
      show BitVec.ofNat 64 1 = 1#64 from rfl,
      show BitVec.ofNat 64 2 = 2#64 from rfl,
      show BitVec.ofNat 64 3 = 3#64 from rfl,
      show BitVec.ofNat 64 4 = 4#64 from rfl,
      show BitVec.ofNat 64 5 = 5#64 from rfl,
      show BitVec.ofNat 64 6 = 6#64 from rfl,
      show BitVec.ofNat 64 7 = 7#64 from rfl]
     simp only [beq_self_eq_true, show (0#64 == 1#64) = false by decide,
       show (0#64 == 2#64) = false by decide, show (0#64 == 3#64) = false by decide,
       show (0#64 == 4#64) = false by decide, show (0#64 == 5#64) = false by decide,
       show (0#64 == 6#64) = false by decide, show (0#64 == 7#64) = false by decide,
       show (1#64 == 0#64) = false by decide, show (1#64 == 2#64) = false by decide,
       show (1#64 == 3#64) = false by decide, show (1#64 == 4#64) = false by decide,
       show (1#64 == 5#64) = false by decide, show (1#64 == 6#64) = false by decide,
       show (1#64 == 7#64) = false by decide, show (2#64 == 0#64) = false by decide,
       show (2#64 == 1#64) = false by decide, show (2#64 == 3#64) = false by decide,
       show (2#64 == 4#64) = false by decide, show (2#64 == 5#64) = false by decide,
       show (2#64 == 6#64) = false by decide, show (2#64 == 7#64) = false by decide,
       show (3#64 == 0#64) = false by decide, show (3#64 == 1#64) = false by decide,
       show (3#64 == 2#64) = false by decide, show (3#64 == 4#64) = false by decide,
       show (3#64 == 5#64) = false by decide, show (3#64 == 6#64) = false by decide,
       show (3#64 == 7#64) = false by decide, show (4#64 == 0#64) = false by decide,
       show (4#64 == 1#64) = false by decide, show (4#64 == 2#64) = false by decide,
       show (4#64 == 3#64) = false by decide, show (4#64 == 5#64) = false by decide,
       show (4#64 == 6#64) = false by decide, show (4#64 == 7#64) = false by decide,
       show (5#64 == 0#64) = false by decide, show (5#64 == 1#64) = false by decide,
       show (5#64 == 2#64) = false by decide, show (5#64 == 3#64) = false by decide,
       show (5#64 == 4#64) = false by decide, show (5#64 == 6#64) = false by decide,
       show (5#64 == 7#64) = false by decide, show (6#64 == 0#64) = false by decide,
       show (6#64 == 1#64) = false by decide, show (6#64 == 2#64) = false by decide,
       show (6#64 == 3#64) = false by decide, show (6#64 == 4#64) = false by decide,
       show (6#64 == 5#64) = false by decide, show (6#64 == 7#64) = false by decide,
       show (7#64 == 0#64) = false by decide, show (7#64 == 1#64) = false by decide,
       show (7#64 == 2#64) = false by decide, show (7#64 == 3#64) = false by decide,
       show (7#64 == 4#64) = false by decide, show (7#64 == 5#64) = false by decide,
       show (7#64 == 6#64) = false by decide,
       Bool.false_eq_true, ↓reduceIte, show (0#64 - 0 : Word) = 0#64 by decide,
       show (0#64 - 1 : Word) = BitVec.allOnes 64 by decide,
       BitVec.and_zero, BitVec.or_zero, BitVec.zero_or, BitVec.and_allOnes]
     exact extractByte_lane_eq w (byteShift be _))

private theorem patchByte_lane_eq (val w : Word) (be : Bool) (k : Nat) (hk : k < 8) :
    (w &&& clearByteMask be k) ||| ((val &&& 0xff#64) <<< byteShift be k) =
      BitVec.ofNat 64
        ((w.toNat &&& (2 ^ 64 - 1 - (0xff <<< byteShift be k))) |||
          ((BitVec.ofNat 8 val.toNat).toNat <<< byteShift be k)) := by
  apply BitVec.eq_of_toNat_eq
  have hsh : byteShift be k ≤ 56 := by
    unfold byteShift; cases be <;> simp <;> omega
  have h2pow : 2 ^ byteShift be k ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hsh
  have hclrLt : 2 ^ 64 - 1 - (0xff <<< byteShift be k) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  have hvalMod : val.toNat &&& 0xff = val.toNat % 256 :=
    Nat.and_two_pow_sub_one_eq_mod val.toNat 8
  have hshValLt : (val.toNat % 256) <<< byteShift be k < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have h1 : val.toNat % 256 ≤ 255 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    calc (val.toNat % 256) * 2 ^ byteShift be k ≤ 255 * 2 ^ 56 := Nat.mul_le_mul h1 h2pow
      _ < 2 ^ 64 := by decide
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, clearByteMask,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hclrLt, show (0xff : Nat) % 2 ^ 64 = 0xff by decide, hvalMod,
    Nat.mod_eq_of_lt hshValLt]
  have horLt : ((w.toNat &&& (2 ^ 64 - 1 - (0xff <<< byteShift be k))) |||
      ((val.toNat % 256) <<< byteShift be k)) < 2 ^ 64 := by
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_le_of_lt Nat.and_le_left w.isLt
    · exact hshValLt
  rw [Nat.mod_eq_of_lt horLt]

theorem patchByteWord_eq_setByte (be : Bool) (addr val w : Word) :
    patchByteWord be addr val w = setByte addr (BitVec.ofNat 8 val.toNat) w be := by
  unfold patchByteWord setByte byteIndex
  rw [and_seven_eq]
  have hmod : addr.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize hk : addr.toNat % 8 = k at hmod ⊢
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [eqMask, wordCmp, boolWord,
      show BitVec.ofNat 64 0 = 0#64 from rfl,
      show BitVec.ofNat 64 1 = 1#64 from rfl,
      show BitVec.ofNat 64 2 = 2#64 from rfl,
      show BitVec.ofNat 64 3 = 3#64 from rfl,
      show BitVec.ofNat 64 4 = 4#64 from rfl,
      show BitVec.ofNat 64 5 = 5#64 from rfl,
      show BitVec.ofNat 64 6 = 6#64 from rfl,
      show BitVec.ofNat 64 7 = 7#64 from rfl]
     simp only [beq_self_eq_true, show (0#64 == 1#64) = false by decide,
       show (0#64 == 2#64) = false by decide, show (0#64 == 3#64) = false by decide,
       show (0#64 == 4#64) = false by decide, show (0#64 == 5#64) = false by decide,
       show (0#64 == 6#64) = false by decide, show (0#64 == 7#64) = false by decide,
       show (1#64 == 0#64) = false by decide, show (1#64 == 2#64) = false by decide,
       show (1#64 == 3#64) = false by decide, show (1#64 == 4#64) = false by decide,
       show (1#64 == 5#64) = false by decide, show (1#64 == 6#64) = false by decide,
       show (1#64 == 7#64) = false by decide, show (2#64 == 0#64) = false by decide,
       show (2#64 == 1#64) = false by decide, show (2#64 == 3#64) = false by decide,
       show (2#64 == 4#64) = false by decide, show (2#64 == 5#64) = false by decide,
       show (2#64 == 6#64) = false by decide, show (2#64 == 7#64) = false by decide,
       show (3#64 == 0#64) = false by decide, show (3#64 == 1#64) = false by decide,
       show (3#64 == 2#64) = false by decide, show (3#64 == 4#64) = false by decide,
       show (3#64 == 5#64) = false by decide, show (3#64 == 6#64) = false by decide,
       show (3#64 == 7#64) = false by decide, show (4#64 == 0#64) = false by decide,
       show (4#64 == 1#64) = false by decide, show (4#64 == 2#64) = false by decide,
       show (4#64 == 3#64) = false by decide, show (4#64 == 5#64) = false by decide,
       show (4#64 == 6#64) = false by decide, show (4#64 == 7#64) = false by decide,
       show (5#64 == 0#64) = false by decide, show (5#64 == 1#64) = false by decide,
       show (5#64 == 2#64) = false by decide, show (5#64 == 3#64) = false by decide,
       show (5#64 == 4#64) = false by decide, show (5#64 == 6#64) = false by decide,
       show (5#64 == 7#64) = false by decide, show (6#64 == 0#64) = false by decide,
       show (6#64 == 1#64) = false by decide, show (6#64 == 2#64) = false by decide,
       show (6#64 == 3#64) = false by decide, show (6#64 == 4#64) = false by decide,
       show (6#64 == 5#64) = false by decide, show (6#64 == 7#64) = false by decide,
       show (7#64 == 0#64) = false by decide, show (7#64 == 1#64) = false by decide,
       show (7#64 == 2#64) = false by decide, show (7#64 == 3#64) = false by decide,
       show (7#64 == 4#64) = false by decide, show (7#64 == 5#64) = false by decide,
       show (7#64 == 6#64) = false by decide,
       Bool.false_eq_true, ↓reduceIte, show (0#64 - 0 : Word) = 0#64 by decide,
       show (0#64 - 1 : Word) = BitVec.allOnes 64 by decide,
       BitVec.and_zero, BitVec.or_zero, BitVec.zero_or, BitVec.and_allOnes]
     exact patchByte_lane_eq val w be _ (by omega))

private theorem byteAlign_add_lt4 (addr : Word) (h4 : addr.toNat % 4 = 0)
    (j : Nat) (hj : j < 4) :
    byteAlign (addr + BitVec.ofNat 64 j) = byteAlign addr ∧
    (addr + BitVec.ofNat 64 j).toNat % 8 = addr.toNat % 8 + j := by
  have hlt : addr.toNat < 2 ^ 64 := addr.isLt
  have hsum : addr.toNat + j < 2 ^ 64 := by omega
  have htoNat : (addr + BitVec.ofNat 64 j).toNat = addr.toNat + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hsum]
  constructor
  · unfold byteAlign; rw [htoNat]
    have : (addr.toNat + j) / 8 = addr.toNat / 8 := by omega
    rw [this]
  · rw [htoNat]; omega

private theorem assemble32_word (w : Word) (baseShift : Nat) (hbase : baseShift = 0 ∨ baseShift = 32)
    (be : Bool) :
    let b0 := (w.toNat >>> (if be then baseShift + 24 else baseShift)) % 256
    let b1 := (w.toNat >>> (if be then baseShift + 16 else baseShift + 8)) % 256
    let b2 := (w.toNat >>> (if be then baseShift + 8 else baseShift + 16)) % 256
    let b3 := (w.toNat >>> (if be then baseShift else baseShift + 24)) % 256
    let s0 := if be then 24 else 0
    let s1 := if be then 16 else 8
    let s2 := if be then 8 else 16
    let s3 := if be then 0 else 24
    BitVec.ofNat 64 (BitVec.ofNat 32 ((((0 ||| b0 <<< s0) ||| b1 <<< s1) ||| b2 <<< s2) ||| b3 <<< s3)).toNat =
      if baseShift = 0 then w &&& 0xffffffff#64 else w >>> 32 := by
  intro b0 b1 b2 b3 s0 s1 s2 s3
  have hlt32 : ((((0 ||| b0 <<< s0) ||| b1 <<< s1) ||| b2 <<< s2) ||| b3 <<< s3) < 2 ^ 32 := by
    have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
    have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
    have hb2 : b2 < 256 := Nat.mod_lt _ (by decide)
    have hb3 : b3 < 256 := Nat.mod_lt _ (by decide)
    have hshift : ∀ (b s : Nat), b < 256 → s ≤ 24 → b <<< s < 2 ^ 32 := fun b s hb hs => by
      rw [Nat.shiftLeft_eq]
      have hp : 2 ^ s ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hs
      calc b * 2 ^ s ≤ 255 * 2 ^ 24 := Nat.mul_le_mul (by omega) hp
        _ < 2 ^ 32 := by decide
    cases be <;> (
      dsimp only [s0, s1, s2, s3]
      exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (by decide)
        (hshift b0 _ hb0 (by decide))) (hshift b1 _ hb1 (by decide)))
        (hshift b2 _ hb2 (by decide))) (hshift b3 _ hb3 (by decide)))
  have hlt64 : ((((0 ||| b0 <<< s0) ||| b1 <<< s1) ||| b2 <<< s2) ||| b3 <<< s3) < 2 ^ 64 :=
    Nat.lt_trans hlt32 (by decide)
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hlt64]
  have hmod256 : ∀ (x k : Nat), (x % 256).testBit k = (decide (k < 8) && x.testBit k) := fun x k => by
    simpa [show (256 : Nat) = 2 ^ 8 by decide] using Nat.testBit_mod_two_pow x 8 k
  by_cases h32 : i < 32
  · have hbits : ((((0 ||| b0 <<< s0) ||| b1 <<< s1) ||| b2 <<< s2) ||| b3 <<< s3).testBit i =
        w.toNat.testBit (baseShift + i) := by
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.false_or, Nat.testBit_shiftLeft]
      have hseg : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
      cases be <;> dsimp only [b0, b1, b2, b3, s0, s1, s2, s3] <;>
        simp only [hmod256, Nat.testBit_shiftRight] <;>
        rcases hseg with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [show i < 8 by omega, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
      · simp [show ¬ (i < 8) by omega, h1, show i - 8 < 8 by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show baseShift + 8 + (i - 8) = baseShift + i by omega]
      · simp [show ¬ (i < 8) by omega, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega, h1, show i - 16 < 8 by omega, show ¬ (24 ≤ i) by omega, show baseShift + 16 + (i - 16) = baseShift + i by omega]
      · simp [show ¬ (i < 8) by omega, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega, show 16 ≤ i by omega, show ¬ (i - 16 < 8) by omega, h1, show i - 24 < 8 by omega, show baseShift + 24 + (i - 24) = baseShift + i by omega]
      · simp [show i < 8 by omega, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
      · simp [show ¬ (i < 8) by omega, h1, show i - 8 < 8 by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show baseShift + 8 + (i - 8) = baseShift + i by omega]
      · simp [show ¬ (i < 8) by omega, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega, h1, show i - 16 < 8 by omega, show ¬ (24 ≤ i) by omega, show baseShift + 16 + (i - 16) = baseShift + i by omega]
      · simp [show ¬ (i < 8) by omega, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega, show 16 ≤ i by omega, show ¬ (i - 16 < 8) by omega, h1, show i - 24 < 8 by omega, show baseShift + 24 + (i - 24) = baseShift + i by omega]
    rw [hbits]
    rcases hbase with rfl | rfl
    · simp only [↓reduceIte, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.testBit_and, Nat.zero_add]
      have hm : (0xffffffff % 2 ^ 64).testBit i = true := by
        have : 0xffffffff % 2 ^ 64 = 2 ^ 32 - 1 := by decide
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h32
      rw [hm, Bool.and_true]
    · simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.toNat_ushiftRight,
        Nat.testBit_shiftRight]
  · have hzero : ((((0 ||| b0 <<< s0) ||| b1 <<< s1) ||| b2 <<< s2) ||| b3 <<< s3).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt32 (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hzero]
    rcases hbase with rfl | rfl
    · simp only [↓reduceIte, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.testBit_and]
      have hm : (0xffffffff % 2 ^ 64).testBit i = false := by
        have : 0xffffffff % 2 ^ 64 = 2 ^ 32 - 1 := by decide
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
      rw [hm, Bool.and_false]
    · simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.toNat_ushiftRight,
        Nat.testBit_shiftRight]
      symm
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))

theorem memLoadByte_eq_extract (memaddrs : List Word) (memory : List (Word × WordLab))
    (be : Bool) (addr : Word) :
    (memLoadByte memaddrs memory be addr).map (fun b => WordLab.Word (BitVec.ofNat 64 b.toNat)) =
      (memLoadWord memaddrs memory (addr &&& alignMask)).map
        (fun wl => match wl with | .Word w => .Word (extractByteWord be addr w)) := by
  unfold memLoadByte
  rw [byteAlign_eq_and]
  cases h : memLoadWord memaddrs memory (addr &&& alignMask) with
  | none => simp [h, Bind.bind, Option.bind]
  | some wl =>
    cases wl with
    | Word w =>
      simp [h, Bind.bind, Option.bind, extractByteWord_eq_getByte]

theorem memStoreByte_eq_patch (memaddrs : List Word) (memory : List (Word × WordLab))
    (be : Bool) (addr val : Word) :
    memStoreByte memaddrs memory be addr (BitVec.ofNat 8 val.toNat) =
      match memLoadWord memaddrs memory (addr &&& alignMask) with
      | none => none
      | some (.Word w) => memStoreWord memaddrs memory (addr &&& alignMask)
          (.Word (patchByteWord be addr val w)) := by
  unfold memStoreByte
  rw [byteAlign_eq_and]
  cases h : memLoadWord memaddrs memory (addr &&& alignMask) with
  | none => simp [h, Bind.bind, Option.bind]
  | some wl =>
    cases wl with
    | Word w =>
      simp [h, Bind.bind, Option.bind, patchByteWord_eq_setByte]

theorem memLoad32_eq_extract (memaddrs : List Word) (memory : List (Word × WordLab))
    (be : Bool) (addr : Word) :
    (memLoad32 memaddrs memory be addr).map (fun w32 => WordLab.Word (BitVec.ofNat 64 w32.toNat)) =
      if addr.toNat % 4 == 0 then
        (memLoadWord memaddrs memory (addr &&& alignMask)).map
          (fun wl => match wl with | .Word w => .Word (extract32Word be addr w))
      else none := by
  unfold memLoad32
  by_cases h4 : addr.toNat % 4 = 0
  · have hb4 : (addr.toNat % 4 != 0) = false := by simp [h4]
    have hb4' : (addr.toNat % 4 == 0) = true := by simp [h4]
    simp only [hb4, hb4', Bool.false_eq_true, ↓reduceIte]
    have ha0 : byteAlign addr = addr &&& alignMask := byteAlign_eq_and addr
    have ha1 := byteAlign_add_lt4 addr h4 1 (by decide)
    have ha2 := byteAlign_add_lt4 addr h4 2 (by decide)
    have ha3 := byteAlign_add_lt4 addr h4 3 (by decide)
    have h0 : byteAlign (addr + 1) = addr &&& alignMask := ha1.1.trans ha0
    have h1 : byteAlign (addr + 2) = addr &&& alignMask := ha2.1.trans ha0
    have h2 : byteAlign (addr + 3) = addr &&& alignMask := ha3.1.trans ha0
    unfold memLoadByte
    rw [ha0, h0, h1, h2]
    cases hw : memLoadWord memaddrs memory (addr &&& alignMask) with
    | none => simp [hw, Bind.bind, Option.bind]
    | some wl =>
      cases wl with
      | Word w =>
        simp only [hw, Bind.bind, Option.bind, Option.map_some, Option.some.injEq,
          WordLab.Word.injEq]
        unfold extract32Word getByte byteIndex
        have ha1' : (addr + 1).toNat % 8 = addr.toNat % 8 + 1 := ha1.2
        have ha2' : (addr + 2).toNat % 8 = addr.toNat % 8 + 2 := ha2.2
        have ha3' : (addr + 3).toNat % 8 = addr.toNat % 8 + 3 := ha3.2
        rw [and_four_eq addr h4, ha1', ha2', ha3']
        have h8 : addr.toNat % 8 = 0 ∨ addr.toNat % 8 = 4 := by omega
        rcases h8 with h0' | h4'
        · simp only [h0', eqMask_ofNat 0 0 (by decide) (by decide),
            eqMask_ofNat 0 4 (by decide) (by decide), ↓reduceIte,
            show ¬ ((0 : Nat) = 4) by decide,
            show BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 from rfl,
            BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]
          cases be
          · have h := assemble32_word w 0 (Or.inl rfl) false
            simpa only [Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons, List.zip_nil_right,
              List.foldl_cons, List.foldl_nil, BitVec.toNat_ofNat] using h
          · have h := assemble32_word w 32 (Or.inr rfl) true
            simpa only [↓reduceIte, show (32 : Nat) ≠ 0 by decide, List.zip_cons_cons,
              List.zip_nil_right, List.foldl_cons, List.foldl_nil, BitVec.toNat_ofNat] using h
        · simp only [h4', eqMask_ofNat 4 4 (by decide) (by decide),
            eqMask_ofNat 4 0 (by decide) (by decide), ↓reduceIte,
            show ¬ ((4 : Nat) = 0) by decide,
            show BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 from rfl,
            BitVec.and_allOnes, BitVec.and_zero, BitVec.zero_or]
          cases be
          · have h := assemble32_word w 32 (Or.inr rfl) false
            simpa only [Bool.false_eq_true, ↓reduceIte, show (32 : Nat) ≠ 0 by decide,
              List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
              BitVec.toNat_ofNat] using h
          · have h := assemble32_word w 0 (Or.inl rfl) true
            simpa only [↓reduceIte, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
              List.foldl_nil, BitVec.toNat_ofNat] using h
  · have hb4 : (addr.toNat % 4 != 0) = true := by simpa using h4
    have hb4' : (addr.toNat % 4 == 0) = false := by simpa using h4
    simp [hb4, hb4']

private theorem insert_insert_same {α β : Type} [BEq α] [LawfulBEq α] (k : α) (v1 v2 : β) (l : List (α × β)) :
    Pancake.insert k v2 (Pancake.insert k v1 l) = Pancake.insert k v2 l := by
  induction l with
  | nil => simp [Pancake.insert]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    simp only [Pancake.insert]
    by_cases h : k = k'
    · subst h; simp [Pancake.insert]
    · have hb : (k == k') = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Pancake.insert, ih]

private theorem memLoadWord_of_insert_same (memaddrs : List Word) (memory : List (Word × WordLab))
    (k : Word) (v : WordLab) (hm : memaddrs.contains k = true) :
    memLoadWord memaddrs (Pancake.insert k v memory) k = some v := by
  have hlk : lookup k (Pancake.insert k v memory) = some v := by
    induction memory with
    | nil => simp [Pancake.insert, lookup]
    | cons hd tl ih =>
      obtain ⟨k', v'⟩ := hd
      simp only [Pancake.insert]
      by_cases h : k = k'
      · subst h; simp [lookup]
      · have hb : (k == k') = false := beq_false_of_ne h
        simp only [hb, Bool.false_eq_true, ↓reduceIte, lookup]
        exact ih
  simp [memLoadWord, List.contains_iff_mem.mp hm, hlk]

private theorem testBit_compl64 (m i : Nat) (hm : m < 2 ^ 64) (hi : i < 64) :
    (2 ^ 64 - 1 - m).testBit i = !m.testBit i := by
  have hbv : BitVec.ofNat 64 (2 ^ 64 - 1 - m) = ~~~ (BitVec.ofNat 64 m) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - m < 2 ^ 64)]
  have hnot : (~~~ (BitVec.ofNat 64 m)).toNat.testBit i = !(BitVec.ofNat 64 m).toNat.testBit i := by
    have := BitVec.getElem_not (x := BitVec.ofNat 64 m) (i := i) hi
    simpa [BitVec.getElem_eq_testBit_toNat] using this
  rw [← hbv] at hnot
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - m < 2 ^ 64)] using hnot

private theorem setByte_four_eq_patch32 (be : Bool) (addr val w : Word)
    (h4 : addr.toNat % 4 = 0) :
    let src : Word32 := BitVec.ofNat 32 val.toNat
    let w1 := setByte addr (getByte32 0 src be) w be
    let w2 := setByte (addr + 1) (getByte32 1 src be) w1 be
    let w3 := setByte (addr + 2) (getByte32 2 src be) w2 be
    setByte (addr + 3) (getByte32 3 src be) w3 be = patch32Word be addr val w := by
  intro src w1 w2 w3
  have ha1 : (addr + 1).toNat % 8 = addr.toNat % 8 + 1 := (byteAlign_add_lt4 addr h4 1 (by decide)).2
  have ha2 : (addr + 2).toNat % 8 = addr.toNat % 8 + 2 := (byteAlign_add_lt4 addr h4 2 (by decide)).2
  have ha3 : (addr + 3).toNat % 8 = addr.toNat % 8 + 3 := (byteAlign_add_lt4 addr h4 3 (by decide)).2
  have h8 : addr.toNat % 8 = 0 ∨ addr.toNat % 8 = 4 := by omega
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · have hsb : ∀ (b : Word8) (v : Word) (idx : Nat), idx < 8 →
        (BitVec.ofNat 64 (((v.toNat &&& (2 ^ 64 - 1 - (0xff <<< (8 * idx)))) |||
          (b.toNat <<< (8 * idx))))).toNat.testBit i =
        if 8 * idx ≤ i ∧ i < 8 * idx + 8 then b.toNat.testBit (i - 8 * idx) else v.toNat.testBit i := by
      intro b v idx hidx
      have hp : 2 ^ (8 * idx) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
      have hmLt : (0xff <<< (8 * idx)) < 2 ^ 64 := by
        rw [Nat.shiftLeft_eq]
        calc 0xff * 2 ^ (8 * idx) ≤ 255 * 2 ^ 56 := Nat.mul_le_mul_left _ hp
          _ < 2 ^ 64 := by decide
      have hlt64 : ((v.toNat &&& (2 ^ 64 - 1 - (0xff <<< (8 * idx)))) ||| (b.toNat <<< (8 * idx))) < 2 ^ 64 := by
        apply Nat.or_lt_two_pow
        · exact Nat.lt_of_le_of_lt Nat.and_le_left v.isLt
        · rw [Nat.shiftLeft_eq]
          have hb : b.toNat ≤ 255 := Nat.le_of_lt_succ b.isLt
          calc b.toNat * 2 ^ (8 * idx) ≤ 255 * 2 ^ 56 := Nat.mul_le_mul hb hp
            _ < 2 ^ 64 := by decide
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_shiftLeft, testBit_compl64 _ i hmLt hi, Nat.testBit_shiftLeft]
      have hff : (0xff : Nat).testBit (i - 8 * idx) = decide (i - 8 * idx < 8) :=
        Nat.testBit_two_pow_sub_one 8 (i - 8 * idx)
      rw [hff]
      by_cases h : 8 * idx ≤ i ∧ i < 8 * idx + 8
      · rw [if_pos h, decide_eq_true h.1, decide_eq_true (by omega : i - 8 * idx < 8)]
        simp
      · rw [if_neg h]
        by_cases hle : 8 * idx ≤ i
        · have hge8 : ¬ (i - 8 * idx < 8) := by omega
          have hbi : b.toNat.testBit (i - 8 * idx) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [decide_eq_true hle, decide_eq_false hge8, hbi]
          simp
        · rw [decide_eq_false hle]
          simp
    have hg32 : ∀ (off : Nat),
        (getByte32 off src be).toNat.testBit (i % 8) =
          val.toNat.testBit (8 * (if be then 3 - off % 4 else off % 4) + i % 8) := by
      intro off
      simp only [getByte32, src, BitVec.toNat_ofNat]
      have hlt8 : i % 8 < 8 := Nat.mod_lt i (by decide)
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt8, Bool.true_and,
        Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
      have hlt32 : 8 * (if be then 3 - off % 4 else off % 4) + i % 8 < 32 := by
        cases be <;> simp <;> omega
      rw [decide_eq_true hlt32, Bool.true_and]
    unfold patch32Word
    rw [and_four_eq addr h4]
    rcases h8 with h0' | h4' <;> cases be
    · simp only [h0', eqMask_ofNat 0 0 (by decide) (by decide),
        eqMask_ofNat 0 4 (by decide) (by decide), ↓reduceIte,
        show ¬ ((0 : Nat) = 4) by decide,
        show BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 from rfl,
        BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero, Bool.false_eq_true]
      dsimp only [w3, w2, w1, setByte, byteIndex]
      rw [h0', ha1, ha2, ha3, h0']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsb _ _ 3 (by decide), hsb _ _ 2 (by decide), hsb _ _ 1 (by decide), hsb _ _ 0 (by decide)]
      simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.testBit_or, Nat.testBit_and]
      have hff : (0xffffffff : Nat) % 2 ^ 64 = 2 ^ 32 - 1 := by decide
      have hhi : (0xffffffff00000000 : Nat) % 2 ^ 64 = (2 ^ 32 - 1) <<< 32 := by decide
      rw [hff, hhi, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      have : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ 32 ≤ i := by omega
      rcases this with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
      · have := hg32 0; simp only [Bool.false_eq_true, ↓reduceIte, show i % 8 = i by omega] at this
        simp [show ¬ (24 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (8 ≤ i) by omega,
          h, show i < 32 by omega, show ¬ (32 ≤ i) by omega, this]
      · have := hg32 1; simp only [Bool.false_eq_true, ↓reduceIte, show i % 8 = i - 8 by omega] at this
        simp [show ¬ (24 ≤ i) by omega, show ¬ (16 ≤ i) by omega, h1, h2,
          show i < 32 by omega, show ¬ (32 ≤ i) by omega, this, show 8 + (i - 8) = i by omega]
      · have := hg32 2; simp only [Bool.false_eq_true, ↓reduceIte, show i % 8 = i - 16 by omega] at this
        simp [show ¬ (24 ≤ i) by omega, h1, h2, show i < 32 by omega, show ¬ (32 ≤ i) by omega,
          this, show 16 + (i - 16) = i by omega]
      · have := hg32 3; simp only [Bool.false_eq_true, ↓reduceIte, show i % 8 = i - 24 by omega] at this
        simp [h1, h2, show i < 32 by omega, show ¬ (32 ≤ i) by omega,
          this, show 24 + (i - 24) = i by omega]
      · simp [show ¬ (i < 32) by omega, show ¬ (i < 24) by omega, show ¬ (i < 16) by omega,
          show ¬ (i < 8) by omega, h, show i - 32 < 32 by omega]
    · simp only [h0', eqMask_ofNat 0 0 (by decide) (by decide),
        eqMask_ofNat 0 4 (by decide) (by decide), ↓reduceIte,
        show ¬ ((0 : Nat) = 4) by decide,
        show BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 from rfl,
        BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]
      dsimp only [w3, w2, w1, setByte, byteIndex]
      rw [h0', ha1, ha2, ha3, h0']
      simp only [↓reduceIte]
      rw [hsb _ _ 4 (by decide), hsb _ _ 5 (by decide), hsb _ _ 6 (by decide), hsb _ _ 7 (by decide)]
      simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        show (0xffffffff : Nat) % 2 ^ 64 = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one]
      have : i < 32 ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
      rcases this with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h, show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
          show ¬ (56 ≤ i) by omega]
      · have := hg32 3; simp only [↓reduceIte, show i % 8 = i - 32 by omega] at this
        simp [h1, h2, show ¬ (i < 32) by omega, hi, show i - 32 < 32 by omega, this]
      · have := hg32 2; simp only [↓reduceIte, show i % 8 = i - 40 by omega] at this
        simp [h1, h2, show ¬ (i < 40) by omega, show ¬ (i < 32) by omega, hi,
          show 32 ≤ i by omega, show i - 32 < 32 by omega, this, show 8 + (i - 40) = i - 32 by omega]
      · have := hg32 1; simp only [↓reduceIte, show i % 8 = i - 48 by omega] at this
        simp [h1, h2, show ¬ (i < 48) by omega, show ¬ (i < 40) by omega, show ¬ (i < 32) by omega,
          hi, show 32 ≤ i by omega, show i - 32 < 32 by omega, this, show 16 + (i - 48) = i - 32 by omega]
      · have := hg32 0; simp only [↓reduceIte, show i % 8 = i - 56 by omega] at this
        simp [h1, h2, show ¬ (i < 56) by omega, show ¬ (i < 48) by omega, show ¬ (i < 40) by omega,
          show ¬ (i < 32) by omega, hi, show 32 ≤ i by omega, show i - 32 < 32 by omega, this,
          show 24 + (i - 56) = i - 32 by omega]
    · simp only [h4', eqMask_ofNat 4 4 (by decide) (by decide),
        eqMask_ofNat 4 0 (by decide) (by decide), ↓reduceIte,
        show ¬ ((4 : Nat) = 0) by decide,
        show BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 from rfl,
        BitVec.and_allOnes, BitVec.and_zero, BitVec.zero_or, Bool.false_eq_true]
      dsimp only [w3, w2, w1, setByte, byteIndex]
      rw [h4', ha1, ha2, ha3, h4']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsb _ _ 7 (by decide), hsb _ _ 6 (by decide), hsb _ _ 5 (by decide), hsb _ _ 4 (by decide)]
      simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        show (0xffffffff : Nat) % 2 ^ 64 = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one]
      have : i < 32 ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
      rcases this with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h, show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
          show ¬ (56 ≤ i) by omega]
      · have := hg32 0; simp only [Bool.false_eq_true, ↓reduceIte, show i % 8 = i - 32 by omega] at this
        simp [h1, h2, show ¬ (i < 32) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
          show ¬ (56 ≤ i) by omega, hi, show i - 32 < 32 by omega, this]
      · have := hg32 1; simp only [Bool.false_eq_true, ↓reduceIte, show i % 8 = i - 40 by omega] at this
        simp [h1, h2, show ¬ (i < 32) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega,
          hi, show 32 ≤ i by omega, show i - 32 < 32 by omega, this, show 8 + (i - 40) = i - 32 by omega]
      · have := hg32 2; simp only [Bool.false_eq_true, ↓reduceIte, show i % 8 = i - 48 by omega] at this
        simp [h1, h2, show ¬ (i < 32) by omega, show ¬ (56 ≤ i) by omega, hi,
          show 32 ≤ i by omega, show i - 32 < 32 by omega, this, show 16 + (i - 48) = i - 32 by omega]
      · have := hg32 3; simp only [Bool.false_eq_true, ↓reduceIte, show i % 8 = i - 56 by omega] at this
        simp [h1, h2, show ¬ (i < 32) by omega, hi, show 32 ≤ i by omega,
          show i - 32 < 32 by omega, this, show 24 + (i - 56) = i - 32 by omega]
    · simp only [h4', eqMask_ofNat 4 4 (by decide) (by decide),
        eqMask_ofNat 4 0 (by decide) (by decide), ↓reduceIte,
        show ¬ ((4 : Nat) = 0) by decide,
        show BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 from rfl,
        BitVec.and_allOnes, BitVec.and_zero, BitVec.zero_or]
      dsimp only [w3, w2, w1, setByte, byteIndex]
      rw [h4', ha1, ha2, ha3, h4']
      simp only [↓reduceIte]
      rw [hsb _ _ 0 (by decide), hsb _ _ 1 (by decide), hsb _ _ 2 (by decide), hsb _ _ 3 (by decide)]
      simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.testBit_or, Nat.testBit_and]
      have hff : (0xffffffff : Nat) % 2 ^ 64 = 2 ^ 32 - 1 := by decide
      have hhi : (0xffffffff00000000 : Nat) % 2 ^ 64 = (2 ^ 32 - 1) <<< 32 := by decide
      rw [hff, hhi, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      have : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ 32 ≤ i := by omega
      rcases this with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
      · have := hg32 3; simp only [↓reduceIte, show i % 8 = i by omega] at this
        simp [h, show i < 32 by omega, show ¬ (32 ≤ i) by omega, this]
      · have := hg32 2; simp only [↓reduceIte, show i % 8 = i - 8 by omega] at this
        simp [h1, h2, show ¬ (i < 8) by omega, show i < 32 by omega, show ¬ (32 ≤ i) by omega,
          this, show 8 + (i - 8) = i by omega]
      · have := hg32 1; simp only [↓reduceIte, show i % 8 = i - 16 by omega] at this
        simp [h1, h2, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show i < 32 by omega,
          show ¬ (32 ≤ i) by omega, this, show 16 + (i - 16) = i by omega]
      · have := hg32 0; simp only [↓reduceIte, show i % 8 = i - 24 by omega] at this
        simp [h1, h2, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega,
          show i < 32 by omega, show ¬ (32 ≤ i) by omega, this, show 24 + (i - 24) = i by omega]
      · simp [show ¬ (i < 32) by omega, show ¬ (i < 24) by omega, show ¬ (i < 16) by omega,
          show ¬ (i < 8) by omega, h, show i - 32 < 32 by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem memStore32_eq_patch (memaddrs : List Word) (memory : List (Word × WordLab))
    (be : Bool) (addr val : Word) :
    memStore32 memaddrs memory be addr val =
      if addr.toNat % 4 == 0 then
        match memLoadWord memaddrs memory (addr &&& alignMask) with
        | none => none
        | some (.Word w) => memStoreWord memaddrs memory (addr &&& alignMask)
            (.Word (patch32Word be addr val w))
      else none := by
  unfold memStore32
  by_cases h4 : addr.toNat % 4 = 0
  · have hb4 : (addr.toNat % 4 != 0) = false := by simp [h4]
    have hb4' : (addr.toNat % 4 == 0) = true := by simp [h4]
    simp only [hb4, hb4', Bool.false_eq_true, ↓reduceIte]
    have ha0 : byteAlign addr = addr &&& alignMask := byteAlign_eq_and addr
    have ha1 := byteAlign_add_lt4 addr h4 1 (by decide)
    have ha2 := byteAlign_add_lt4 addr h4 2 (by decide)
    have ha3 := byteAlign_add_lt4 addr h4 3 (by decide)
    have h0 : byteAlign (addr + 1) = addr &&& alignMask := ha1.1.trans ha0
    have h1 : byteAlign (addr + 2) = addr &&& alignMask := ha2.1.trans ha0
    have h2 : byteAlign (addr + 3) = addr &&& alignMask := ha3.1.trans ha0
    cases hw : memLoadWord memaddrs memory (addr &&& alignMask) with
    | none =>
      unfold memStoreByte
      rw [ha0]; dsimp only; rw [hw]
      simp [Bind.bind, Option.bind]
    | some wl =>
      cases wl with
      | Word w =>
        have hmem : memaddrs.contains (addr &&& alignMask) = true := by
          unfold memLoadWord at hw
          split at hw
          · assumption
          · cases hw
        have hstep : ∀ (a' : Word) (b' : Word8) (m' : List (Word × WordLab)) (w' : Word),
            byteAlign a' = addr &&& alignMask →
            memLoadWord memaddrs m' (addr &&& alignMask) = some (.Word w') →
            memStoreByte memaddrs m' be a' b' =
              some (Pancake.insert (addr &&& alignMask) (.Word (setByte a' b' w' be)) m') := by
          intro a' b' m' w' ha' hl'
          unfold memStoreByte
          rw [ha']; dsimp only; rw [hl']
          simp [Bind.bind, Option.bind, memStoreWord, List.contains_iff_mem.mp hmem]
        let src : Word32 := BitVec.ofNat 32 val.toNat
        let w1 := setByte addr (getByte32 0 src be) w be
        let m1 := Pancake.insert (addr &&& alignMask) (.Word w1) memory
        let w2 := setByte (addr + 1) (getByte32 1 src be) w1 be
        let m2 := Pancake.insert (addr &&& alignMask) (.Word w2) m1
        let w3 := setByte (addr + 2) (getByte32 2 src be) w2 be
        let m3 := Pancake.insert (addr &&& alignMask) (.Word w3) m2
        have h1' := hstep addr (getByte32 0 src be) memory w ha0 hw
        have h2' := hstep (addr + 1) (getByte32 1 src be) m1 w1 h0
          (memLoadWord_of_insert_same memaddrs memory (addr &&& alignMask) (.Word w1) hmem)
        have h3' := hstep (addr + 2) (getByte32 2 src be) m2 w2 h1
          (memLoadWord_of_insert_same memaddrs m1 (addr &&& alignMask) (.Word w2) hmem)
        have h4' := hstep (addr + 3) (getByte32 3 src be) m3 w3 h2
          (memLoadWord_of_insert_same memaddrs m2 (addr &&& alignMask) (.Word w3) hmem)
        change (memStoreByte memaddrs memory be addr (getByte32 0 src be) >>=
          fun m1 => memStoreByte memaddrs m1 be (addr + 1) (getByte32 1 src be) >>=
          fun m2 => memStoreByte memaddrs m2 be (addr + 2) (getByte32 2 src be) >>=
          fun m3 => memStoreByte memaddrs m3 be (addr + 3) (getByte32 3 src be)) = _
        rw [h1', Option.bind_eq_bind, Option.bind_some, h2', Option.bind_some,
          h3', Option.bind_some, h4']
        simp only [m3, m2, m1, w3, w2, w1, src, memStoreWord, hmem, ↓reduceIte, insert_insert_same,
          setByte_four_eq_patch32 be addr val w h4]
  · have hb4 : (addr.toNat % 4 != 0) = true := by simpa using h4
    have hb4' : (addr.toNat % 4 == 0) = false := by simpa using h4
    simp [hb4, hb4']

/-! ## Subword fragment AST (`SExp` / `SStmt`) and `FExp` / `FStmt` lowering -/

/-- Expressions extending `FExp` with `loadByte` and `load32`. -/
inductive SExp where
  | const (w : Word)
  | var (i : Nat)
  | load (addr : SExp)
  | loadByte (addr : SExp)
  | load32 (addr : SExp)
  | op (o : Binop) (a b : SExp)
  | mul (a b : SExp)
  | cmp (c : Cmp) (a b : SExp)
  | shift (sh : Shift) (a : SExp) (n : Nat)
  deriving Repr

/-- Statements extending `FStmt` with `storeByte` and `store32`. -/
inductive SStmt where
  | skip
  | assign (i : Nat) (e : SExp)
  | store (addr val : SExp)
  | storeByte (addr val : SExp)
  | store32 (addr val : SExp)
  | seq (a b : SStmt)
  | ite (c : SExp) (t e : SStmt)
  | while (bound : Nat) (c : SExp) (body : SStmt)
  deriving Repr

def SExp.toCrep : SExp → Crep.Exp
  | .const w => .Const w
  | .var i => .Var i
  | .load a => .Load a.toCrep
  | .loadByte a => .LoadByte a.toCrep
  | .load32 a => .Load32 a.toCrep
  | .op o a b => .Op o [a.toCrep, b.toCrep]
  | .mul a b => .CrepopMul [a.toCrep, b.toCrep]
  | .cmp c a b => .Cmp c a.toCrep b.toCrep
  | .shift sh a n => .Shift sh a.toCrep n

def SStmt.toCrep : SStmt → Crep.Prog
  | .skip => .Skip
  | .assign i e => .Assign i e.toCrep
  | .store a v => .Store a.toCrep v.toCrep
  | .storeByte a v => .StoreByte a.toCrep v.toCrep
  | .store32 a v => .Store32 a.toCrep v.toCrep
  | .seq a b => .Seq a.toCrep b.toCrep
  | .ite c t e => .If c.toCrep t.toCrep e.toCrep
  | .while _ c b => .While c.toCrep b.toCrep

def SExp.ofCrep : Crep.Exp → Option SExp
  | .Const w => some (.const w)
  | .Var i => some (.var i)
  | .Load a => (SExp.ofCrep a).map .load
  | .LoadByte a => (SExp.ofCrep a).map .loadByte
  | .Load32 a => (SExp.ofCrep a).map .load32
  | .Op o [a, b] =>
    match SExp.ofCrep a, SExp.ofCrep b with
    | some a', some b' => some (.op o a' b')
    | _, _ => none
  | .CrepopMul [a, b] =>
    match SExp.ofCrep a, SExp.ofCrep b with
    | some a', some b' => some (.mul a' b')
    | _, _ => none
  | .Cmp c a b =>
    match SExp.ofCrep a, SExp.ofCrep b with
    | some a', some b' => some (.cmp c a' b')
    | _, _ => none
  | .Shift sh a n => (SExp.ofCrep a).map fun a' => .shift sh a' n
  | _ => none

def SStmt.ofCrep (bound : Nat) : Crep.Prog → Option SStmt
  | .Skip => some .skip
  | .Assign i e => (SExp.ofCrep e).map (.assign i)
  | .Store a v =>
    match SExp.ofCrep a, SExp.ofCrep v with
    | some a', some v' => some (.store a' v')
    | _, _ => none
  | .StoreByte a v =>
    match SExp.ofCrep a, SExp.ofCrep v with
    | some a', some v' => some (.storeByte a' v')
    | _, _ => none
  | .Store32 a v =>
    match SExp.ofCrep a, SExp.ofCrep v with
    | some a', some v' => some (.store32 a' v')
    | _, _ => none
  | .Seq a b =>
    match SStmt.ofCrep bound a, SStmt.ofCrep bound b with
    | some a', some b' => some (.seq a' b')
    | _, _ => none
  | .If c t e =>
    match SExp.ofCrep c, SStmt.ofCrep bound t, SStmt.ofCrep bound e with
    | some c', some t', some e' => some (.ite c' t' e')
    | _, _, _ => none
  | .While c b =>
    match SExp.ofCrep c, SStmt.ofCrep bound b with
    | some c', some b' => some (.while bound c' b')
    | _, _ => none
  | _ => none

theorem SExp.toCrep_ofCrep : ∀ (e : Crep.Exp) (f : SExp), SExp.ofCrep e = some f → f.toCrep = e
  | .Const _, f, h => by simp [SExp.ofCrep] at h; subst h; rfl
  | .Var _, f, h => by simp [SExp.ofCrep] at h; subst h; rfl
  | .Load a, f, h => by
    simp only [SExp.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h; simp [SExp.toCrep, SExp.toCrep_ofCrep a a' ha]
  | .LoadByte a, f, h => by
    simp only [SExp.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h; simp [SExp.toCrep, SExp.toCrep_ofCrep a a' ha]
  | .Load32 a, f, h => by
    simp only [SExp.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h; simp [SExp.toCrep, SExp.toCrep_ofCrep a a' ha]
  | .Op o args, f, h => by
    cases args with
    | nil => simp [SExp.ofCrep] at h
    | cons a rest =>
      cases rest with
      | nil => simp [SExp.ofCrep] at h
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [SExp.ofCrep] at h
        | nil =>
          simp only [SExp.ofCrep] at h
          cases ha : SExp.ofCrep a <;> cases hb : SExp.ofCrep b <;> simp [ha, hb] at h
          subst h; simp [SExp.toCrep, SExp.toCrep_ofCrep a _ ha, SExp.toCrep_ofCrep b _ hb]
  | .CrepopMul args, f, h => by
    cases args with
    | nil => simp [SExp.ofCrep] at h
    | cons a rest =>
      cases rest with
      | nil => simp [SExp.ofCrep] at h
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [SExp.ofCrep] at h
        | nil =>
          simp only [SExp.ofCrep] at h
          cases ha : SExp.ofCrep a <;> cases hb : SExp.ofCrep b <;> simp [ha, hb] at h
          subst h; simp [SExp.toCrep, SExp.toCrep_ofCrep a _ ha, SExp.toCrep_ofCrep b _ hb]
  | .Cmp c a b, f, h => by
    simp only [SExp.ofCrep] at h
    cases ha : SExp.ofCrep a <;> cases hb : SExp.ofCrep b <;> simp [ha, hb] at h
    subst h; simp [SExp.toCrep, SExp.toCrep_ofCrep a _ ha, SExp.toCrep_ofCrep b _ hb]
  | .Shift sh a n, f, h => by
    simp only [SExp.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h; simp [SExp.toCrep, SExp.toCrep_ofCrep a a' ha]
  | .LoadGlob _, _, h | .BaseAddr, _, h | .TopAddr, _, h => by simp [SExp.ofCrep] at h

theorem SStmt.toCrep_ofCrep (bound : Nat) :
    ∀ (p : Crep.Prog) (f : SStmt), SStmt.ofCrep bound p = some f → f.toCrep = p
  | .Skip, f, h => by simp [SStmt.ofCrep] at h; subst h; rfl
  | .Assign i e, f, h => by
    simp only [SStmt.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨e', he, rfl⟩ := h; simp [SStmt.toCrep, SExp.toCrep_ofCrep e e' he]
  | .Store a v, f, h => by
    simp only [SStmt.ofCrep] at h
    cases ha : SExp.ofCrep a <;> cases hv : SExp.ofCrep v <;> simp [ha, hv] at h
    subst h; simp [SStmt.toCrep, SExp.toCrep_ofCrep a _ ha, SExp.toCrep_ofCrep v _ hv]
  | .StoreByte a v, f, h => by
    simp only [SStmt.ofCrep] at h
    cases ha : SExp.ofCrep a <;> cases hv : SExp.ofCrep v <;> simp [ha, hv] at h
    subst h; simp [SStmt.toCrep, SExp.toCrep_ofCrep a _ ha, SExp.toCrep_ofCrep v _ hv]
  | .Store32 a v, f, h => by
    simp only [SStmt.ofCrep] at h
    cases ha : SExp.ofCrep a <;> cases hv : SExp.ofCrep v <;> simp [ha, hv] at h
    subst h; simp [SStmt.toCrep, SExp.toCrep_ofCrep a _ ha, SExp.toCrep_ofCrep v _ hv]
  | .Seq a b, f, h => by
    simp only [SStmt.ofCrep] at h
    cases ha : SStmt.ofCrep bound a <;> cases hb : SStmt.ofCrep bound b <;> simp [ha, hb] at h
    subst h; simp [SStmt.toCrep, SStmt.toCrep_ofCrep bound a _ ha, SStmt.toCrep_ofCrep bound b _ hb]
  | .If c t e, f, h => by
    simp only [SStmt.ofCrep] at h
    cases hc : SExp.ofCrep c <;> cases ht : SStmt.ofCrep bound t <;> cases he : SStmt.ofCrep bound e <;>
      simp [hc, ht, he] at h
    subst h
    simp [SStmt.toCrep, SExp.toCrep_ofCrep c _ hc, SStmt.toCrep_ofCrep bound t _ ht,
      SStmt.toCrep_ofCrep bound e _ he]
  | .While c b, f, h => by
    simp only [SStmt.ofCrep] at h
    cases hc : SExp.ofCrep c <;> cases hb : SStmt.ofCrep bound b <;> simp [hc, hb] at h
    subst h; simp [SStmt.toCrep, SExp.toCrep_ofCrep c _ hc, SStmt.toCrep_ofCrep bound b _ hb]
  | .Dec _ _ _, _, h | .StoreGlob _ _, _, h | .Break, _, h | .Continue, _, h
  | .Call _ _ _, _, h | .ExtCall _ _ _ _ _, _, h | .Raise _, _, h | .Return _, _, h
  | .ShMem _ _ _, _, h | .Tick, _, h => by simp [SStmt.ofCrep] at h

/-! ## Lowering `SExp` / `SStmt` into pure 64-bit `FExp` / `FStmt` -/

/-- `FExp` computing `eqMask a k` (`0 - (a == k)`). -/
def eqMaskE (a k : FExp) : FExp :=
  .op .Sub (.const 0#64) (.cmp .Equal a k)

/-- `FExp` computing `extractByteWord be (var ta) (var tw)` (zero memory loads). -/
def extractByteE (be : Bool) (ta tw : Nat) : FExp :=
  let off := FExp.op .And (.var ta) (.const 7#64)
  let lane (k : Nat) : FExp :=
    .op .And (.op .And (.shift .Lsr (.var tw) (byteShift be k)) (.const 0xff#64))
      (eqMaskE off (.const (BitVec.ofNat 64 k)))
  .op .Or (.op .Or (.op .Or (.op .Or (.op .Or (.op .Or (.op .Or (lane 0) (lane 1)) (lane 2))
    (lane 3)) (lane 4)) (lane 5)) (lane 6)) (lane 7)

/-- `FExp` computing `patchByteWord be (var ta) (var tv) (var tw)` (zero memory loads). -/
def patchByteE (be : Bool) (ta tv tw : Nat) : FExp :=
  let off := FExp.op .And (.var ta) (.const 7#64)
  let b := FExp.op .And (.var tv) (.const 0xff#64)
  let lane (k : Nat) : FExp :=
    .op .And (.op .Or (.op .And (.var tw) (.const (clearByteMask be k)))
      (.shift .Lsl b (byteShift be k)))
      (eqMaskE off (.const (BitVec.ofNat 64 k)))
  .op .Or (.op .Or (.op .Or (.op .Or (.op .Or (.op .Or (.op .Or (lane 0) (lane 1)) (lane 2))
    (lane 3)) (lane 4)) (lane 5)) (lane 6)) (lane 7)

/-- `FExp` computing `extract32Word be (var ta) (var tw)` (zero memory loads). -/
def extract32E (be : Bool) (ta tw : Nat) : FExp :=
  let isOff0 := eqMaskE (.op .And (.var ta) (.const 4#64)) (.const 0#64)
  let isOff4 := eqMaskE (.op .And (.var ta) (.const 4#64)) (.const 4#64)
  let lo := FExp.op .And (.var tw) (.const 0xffffffff#64)
  let hi := FExp.shift .Lsr (.var tw) 32
  if be then .op .Or (.op .And hi isOff0) (.op .And lo isOff4)
  else .op .Or (.op .And lo isOff0) (.op .And hi isOff4)

/-- `FExp` computing `patch32Word be (var ta) (var tv) (var tw)` (zero memory loads). -/
def patch32E (be : Bool) (ta tv tw : Nat) : FExp :=
  let isOff0 := eqMaskE (.op .And (.var ta) (.const 4#64)) (.const 0#64)
  let isOff4 := eqMaskE (.op .And (.var ta) (.const 4#64)) (.const 4#64)
  let v32 := FExp.op .And (.var tv) (.const 0xffffffff#64)
  let putLo := FExp.op .Or (.op .And (.var tw) (.const 0xffffffff00000000#64)) v32
  let putHi := FExp.op .Or (.op .And (.var tw) (.const 0x00000000ffffffff#64)) (.shift .Lsl v32 32)
  if be then .op .Or (.op .And putHi isOff0) (.op .And putLo isOff4)
  else .op .Or (.op .And putLo isOff0) (.op .And putHi isOff4)

/-- Failure guard: sets `ok := false` iff `(var ta &&& 3) != 0` (misaligned 32-bit address). -/
def checkAlign4 (ta : Nat) : FStmt :=
  .ite (.cmp .NotTest (.var ta) (.const 3#64)) (.while 0 (.const 1#64) .skip) .skip

/-- Scratch slots needed above `dst` to evaluate `e : SExp`. -/
def SExp.scratch : SExp → Nat
  | .const _ | .var _ => 1
  | .load a | .shift _ a _ => a.scratch
  | .loadByte a | .load32 a => max a.scratch 2
  | .op _ a b | .mul a b | .cmp _ a b => max a.scratch (1 + b.scratch)

/-- Scratch slots needed above `base` to lower `p : SStmt`. -/
def SStmt.scratch : SStmt → Nat
  | .skip => 0
  | .assign _ e => e.scratch
  | .store a v => max a.scratch (1 + v.scratch)
  | .storeByte a v | .store32 a v => max 3 (max a.scratch (1 + v.scratch))
  | .seq a b => max a.scratch b.scratch
  | .ite c t e => max c.scratch (max t.scratch e.scratch)
  | .while _ c b => max c.scratch (1 + b.scratch)

/-- Lower `e : SExp` into an `FStmt` writing `e`'s value into slot `dst` (using only scratch
slots `≥ dst`). -/
def lowerExp (be : Bool) (dst : Nat) : SExp → FStmt
  | .const w => .assign dst (.const w)
  | .var i => .assign dst (.var i)
  | .load a => .seq (lowerExp be dst a) (.assign dst (.load (.var dst)))
  | .loadByte a =>
    .seq (lowerExp be dst a)
      (.seq (.assign (dst + 1) (.load (.op .And (.var dst) (.const alignMask))))
        (.assign dst (extractByteE be dst (dst + 1))))
  | .load32 a =>
    .seq (lowerExp be dst a)
      (.seq (checkAlign4 dst)
        (.seq (.assign (dst + 1) (.load (.op .And (.var dst) (.const alignMask))))
          (.assign dst (extract32E be dst (dst + 1)))))
  | .op o a b =>
    .seq (lowerExp be dst a)
      (.seq (lowerExp be (dst + 1) b)
        (.assign dst (.op o (.var dst) (.var (dst + 1)))))
  | .mul a b =>
    .seq (lowerExp be dst a)
      (.seq (lowerExp be (dst + 1) b)
        (.assign dst (.mul (.var dst) (.var (dst + 1)))))
  | .cmp c a b =>
    .seq (lowerExp be dst a)
      (.seq (lowerExp be (dst + 1) b)
        (.assign dst (.cmp c (.var dst) (.var (dst + 1)))))
  | .shift sh a n =>
    .seq (lowerExp be dst a) (.assign dst (.shift sh (.var dst) n))

/-- Lower `p : SStmt` into an `FStmt` using scratch slots `≥ base`. -/
def lowerStmt (be : Bool) (base : Nat) : SStmt → FStmt
  | .skip => .skip
  | .assign i e => .seq (lowerExp be base e) (.assign i (.var base))
  | .store a v =>
    .seq (lowerExp be base a)
      (.seq (lowerExp be (base + 1) v)
        (.store (.var base) (.var (base + 1))))
  | .storeByte a v =>
    .seq (lowerExp be base a)
      (.seq (lowerExp be (base + 1) v)
        (.seq (.assign (base + 2) (.load (.op .And (.var base) (.const alignMask))))
          (.store (.op .And (.var base) (.const alignMask))
            (patchByteE be base (base + 1) (base + 2)))))
  | .store32 a v =>
    .seq (lowerExp be base a)
      (.seq (lowerExp be (base + 1) v)
        (.seq (checkAlign4 base)
          (.seq (.assign (base + 2) (.load (.op .And (.var base) (.const alignMask))))
            (.store (.op .And (.var base) (.const alignMask))
              (patch32E be base (base + 1) (base + 2))))))
  | .seq a b => .seq (lowerStmt be base a) (lowerStmt be base b)
  | .ite c t e =>
    .seq (lowerExp be base c) (.ite (.var base) (lowerStmt be base t) (lowerStmt be base e))
  | .while n c b =>
    .seq (lowerExp be base c)
      (.while n (.var base) (.seq (lowerStmt be (base + 1) b) (lowerExp be base c)))

/-- Well-formedness of `SExp` over user layout `L`. -/
def SExp.WF (L : Layout) : SExp → Prop
  | .const _ => True
  | .var i => i < L.nvars
  | .load a | .loadByte a | .load32 a => a.WF L
  | .op _ a b | .mul a b | .cmp _ a b => a.WF L ∧ b.WF L
  | .shift _ a n => n < 64 ∧ a.WF L

/-- Well-formedness of `SStmt` over user layout `L`. -/
def SStmt.WF (L : Layout) : SStmt → Prop
  | .skip => True
  | .assign i e => i < L.nvars ∧ e.WF L
  | .store a v | .storeByte a v | .store32 a v => a.WF L ∧ v.WF L
  | .seq a b => a.WF L ∧ b.WF L
  | .ite c t e => c.WF L ∧ t.WF L ∧ e.WF L
  | .while _ c b => c.WF L ∧ b.WF L

/-- Word-bounded loop trip counts for `SStmt`. -/
def SStmt.BoundsWord : SStmt → Prop
  | .skip | .assign _ _ | .store _ _ | .storeByte _ _ | .store32 _ _ => True
  | .seq a b => a.BoundsWord ∧ b.BoundsWord
  | .ite _ t e => t.BoundsWord ∧ e.BoundsWord
  | .while n _ b => n < W64 ∧ b.BoundsWord

/-- Recognition installs the same machine clock at every loop, including both
branches of conditionals. It does not cast an arbitrary trip count to a word. -/
theorem SStmt.boundsWord_ofCrep (clock : BitVec 64) :
    ∀ (p : Crep.Prog) (f : SStmt), SStmt.ofCrep clock.toNat p = some f → f.BoundsWord
  | .Skip, _, h => by simp [SStmt.ofCrep] at h; subst h; trivial
  | .Assign _ _, _, h => by
    simp only [SStmt.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; trivial
  | .Store a v, _, h | .StoreByte a v, _, h | .Store32 a v, _, h => by
    simp only [SStmt.ofCrep] at h
    cases ha : SExp.ofCrep a <;> cases hv : SExp.ofCrep v <;> simp [ha, hv] at h
    subst h; trivial
  | .Seq a b, _, h => by
    simp only [SStmt.ofCrep] at h
    cases ha : SStmt.ofCrep clock.toNat a <;> cases hb : SStmt.ofCrep clock.toNat b <;> simp [ha, hb] at h
    subst h
    exact ⟨SStmt.boundsWord_ofCrep clock a _ ha, SStmt.boundsWord_ofCrep clock b _ hb⟩
  | .If c t e, _, h => by
    simp only [SStmt.ofCrep] at h
    cases hc : SExp.ofCrep c <;> cases ht : SStmt.ofCrep clock.toNat t <;>
      cases he : SStmt.ofCrep clock.toNat e <;> simp [hc, ht, he] at h
    subst h
    exact ⟨SStmt.boundsWord_ofCrep clock t _ ht, SStmt.boundsWord_ofCrep clock e _ he⟩
  | .While c b, _, h => by
    simp only [SStmt.ofCrep] at h
    cases hc : SExp.ofCrep c <;> cases hb : SStmt.ofCrep clock.toNat b <;> simp [hc, hb] at h
    subst h
    exact ⟨clock.isLt, SStmt.boundsWord_ofCrep clock b _ hb⟩
  | .Dec _ _ _, _, h | .StoreGlob _ _, _, h | .Break, _, h | .Continue, _, h
  | .Call _ _ _, _, h | .ExtCall _ _ _ _ _, _, h | .Raise _, _, h | .Return _, _, h
  | .ShMem _ _ _, _, h | .Tick, _, h => by simp [SStmt.ofCrep] at h

/-- Extended layout adding `p.scratch` scratch variable slots above `L.nvars`. -/
def extLayout (L : Layout) (p : SStmt) : Layout :=
  ⟨L.nvars + p.scratch, L.ncells, L.base⟩

/-- Extend a user state `s` with `k` zeroed scratch variable slots. -/
def extState (s : MSt) (k : Nat) : MSt :=
  { s with vars := s.vars ++ List.replicate k 0#64 }

/-- Project an extended state back to the `nv` user variable slots. -/
def dropScratch (nv : Nat) (s : MSt) : MSt :=
  { s with vars := s.vars.take nv }

/-! ## Well-formedness and bounds preservation -/

private theorem extractByteE_wf (L : Layout) (be : Bool) (ta tw : Nat)
    (ha : ta < L.nvars) (hw : tw < L.nvars) : (extractByteE be ta tw).WF L := by
  have hsh : ∀ k < 8, byteShift be k < 64 := by
    intro k hk; unfold byteShift; cases be <;> simp <;> omega
  have hlane : ∀ k < 8,
      (FExp.op .And (.op .And (.shift .Lsr (.var tw) (byteShift be k)) (.const 0xff#64))
        (eqMaskE (.op .And (.var ta) (.const 7#64)) (.const (BitVec.ofNat 64 k)))).WF L :=
    fun k hk => ⟨⟨⟨hsh k hk, hw⟩, trivial⟩, ⟨trivial, ⟨ha, trivial⟩, trivial⟩⟩
  exact ⟨⟨⟨⟨⟨⟨⟨hlane 0 (by decide), hlane 1 (by decide)⟩, hlane 2 (by decide)⟩,
    hlane 3 (by decide)⟩, hlane 4 (by decide)⟩, hlane 5 (by decide)⟩,
    hlane 6 (by decide)⟩, hlane 7 (by decide)⟩

private theorem patchByteE_wf (L : Layout) (be : Bool) (ta tv tw : Nat)
    (ha : ta < L.nvars) (hv : tv < L.nvars) (hw : tw < L.nvars) :
    (patchByteE be ta tv tw).WF L := by
  have hsh : ∀ k < 8, byteShift be k < 64 := by
    intro k hk; unfold byteShift; cases be <;> simp <;> omega
  have hlane : ∀ k < 8,
      (FExp.op .And (.op .Or (.op .And (.var tw) (.const (clearByteMask be k)))
        (.shift .Lsl (.op .And (.var tv) (.const 0xff#64)) (byteShift be k)))
        (eqMaskE (.op .And (.var ta) (.const 7#64)) (.const (BitVec.ofNat 64 k)))).WF L :=
    fun k hk => ⟨⟨⟨hw, trivial⟩, ⟨hsh k hk, ⟨hv, trivial⟩⟩⟩, ⟨trivial, ⟨ha, trivial⟩, trivial⟩⟩
  exact ⟨⟨⟨⟨⟨⟨⟨hlane 0 (by decide), hlane 1 (by decide)⟩, hlane 2 (by decide)⟩,
    hlane 3 (by decide)⟩, hlane 4 (by decide)⟩, hlane 5 (by decide)⟩,
    hlane 6 (by decide)⟩, hlane 7 (by decide)⟩

private theorem extract32E_wf (L : Layout) (be : Bool) (ta tw : Nat)
    (ha : ta < L.nvars) (hw : tw < L.nvars) : (extract32E be ta tw).WF L := by
  unfold extract32E
  cases be
  · exact ⟨⟨⟨hw, trivial⟩, ⟨trivial, ⟨ha, trivial⟩, trivial⟩⟩,
      ⟨⟨by decide, hw⟩, ⟨trivial, ⟨ha, trivial⟩, trivial⟩⟩⟩
  · exact ⟨⟨⟨by decide, hw⟩, ⟨trivial, ⟨ha, trivial⟩, trivial⟩⟩,
      ⟨⟨hw, trivial⟩, ⟨trivial, ⟨ha, trivial⟩, trivial⟩⟩⟩

private theorem patch32E_wf (L : Layout) (be : Bool) (ta tv tw : Nat)
    (ha : ta < L.nvars) (hv : tv < L.nvars) (hw : tw < L.nvars) :
    (patch32E be ta tv tw).WF L := by
  unfold patch32E
  cases be
  · exact ⟨⟨⟨⟨hw, trivial⟩, ⟨hv, trivial⟩⟩, ⟨trivial, ⟨ha, trivial⟩, trivial⟩⟩,
      ⟨⟨⟨hw, trivial⟩, ⟨by decide, ⟨hv, trivial⟩⟩⟩, ⟨trivial, ⟨ha, trivial⟩, trivial⟩⟩⟩
  · exact ⟨⟨⟨⟨hw, trivial⟩, ⟨by decide, ⟨hv, trivial⟩⟩⟩, ⟨trivial, ⟨ha, trivial⟩, trivial⟩⟩,
      ⟨⟨⟨hw, trivial⟩, ⟨hv, trivial⟩⟩, ⟨trivial, ⟨ha, trivial⟩, trivial⟩⟩⟩

theorem SExp.scratch_pos : ∀ e : SExp, 1 ≤ e.scratch
  | .const _ | .var _ => Nat.le_refl 1
  | .load a | .shift _ a _ => SExp.scratch_pos a
  | .loadByte _ | .load32 _ => by simp only [SExp.scratch]; omega
  | .op _ a _ | .mul a _ | .cmp _ a _ =>
    Nat.le_trans (SExp.scratch_pos a) (Nat.le_max_left _ _)

theorem lowerExp_wf (L L' : Layout) (be : Bool) (e : SExp) (dst : Nat)
    (hnv : L.nvars ≤ L'.nvars) (hdst : dst + e.scratch ≤ L'.nvars) (hwf : e.WF L) :
    (lowerExp be dst e).WF L' := by
  induction e generalizing dst with
  | const _ =>
    dsimp only [lowerExp, FStmt.WF, FExp.WF]
    exact ⟨by simp [SExp.scratch] at hdst; omega, trivial⟩
  | var i =>
    dsimp only [lowerExp, FStmt.WF, FExp.WF]
    exact ⟨by simp [SExp.scratch] at hdst; omega, Nat.lt_of_lt_of_le hwf hnv⟩
  | load a iha =>
    have ha := SExp.scratch_pos a
    simp only [SExp.scratch] at hdst
    dsimp only [lowerExp, FStmt.WF, FExp.WF]
    exact ⟨iha dst hdst hwf, by omega, by omega⟩
  | loadByte a iha =>
    simp only [SExp.scratch] at hdst
    have h1 : a.scratch ≤ max a.scratch 2 := Nat.le_max_left _ _
    have h2 : 2 ≤ max a.scratch 2 := Nat.le_max_right _ _
    dsimp only [lowerExp, FStmt.WF, FExp.WF]
    exact ⟨iha dst (by omega) hwf, ⟨by omega, ⟨by omega, trivial⟩⟩,
      ⟨by omega, extractByteE_wf L' be dst (dst + 1) (by omega) (by omega)⟩⟩
  | load32 a iha =>
    simp only [SExp.scratch] at hdst
    have h1 : a.scratch ≤ max a.scratch 2 := Nat.le_max_left _ _
    have h2 : 2 ≤ max a.scratch 2 := Nat.le_max_right _ _
    dsimp only [lowerExp, checkAlign4, FStmt.WF, FExp.WF]
    exact ⟨iha dst (by omega) hwf,
      ⟨⟨⟨by omega, trivial⟩, ⟨trivial, trivial⟩, trivial⟩,
        ⟨⟨by omega, ⟨by omega, trivial⟩⟩,
          ⟨by omega, extract32E_wf L' be dst (dst + 1) (by omega) (by omega)⟩⟩⟩⟩
  | op o a b iha ihb =>
    simp only [SExp.scratch] at hdst
    have ha := SExp.scratch_pos a
    have hb := SExp.scratch_pos b
    have h1 : a.scratch ≤ max a.scratch (1 + b.scratch) := Nat.le_max_left _ _
    have h2 : 1 + b.scratch ≤ max a.scratch (1 + b.scratch) := Nat.le_max_right _ _
    dsimp only [lowerExp, FStmt.WF, FExp.WF]
    exact ⟨iha dst (by omega) hwf.1, ihb (dst + 1) (by omega) hwf.2, by omega, by omega, by omega⟩
  | mul a b iha ihb =>
    simp only [SExp.scratch] at hdst
    have ha := SExp.scratch_pos a
    have hb := SExp.scratch_pos b
    have h1 : a.scratch ≤ max a.scratch (1 + b.scratch) := Nat.le_max_left _ _
    have h2 : 1 + b.scratch ≤ max a.scratch (1 + b.scratch) := Nat.le_max_right _ _
    dsimp only [lowerExp, FStmt.WF, FExp.WF]
    exact ⟨iha dst (by omega) hwf.1, ihb (dst + 1) (by omega) hwf.2, by omega, by omega, by omega⟩
  | cmp c a b iha ihb =>
    simp only [SExp.scratch] at hdst
    have ha := SExp.scratch_pos a
    have hb := SExp.scratch_pos b
    have h1 : a.scratch ≤ max a.scratch (1 + b.scratch) := Nat.le_max_left _ _
    have h2 : 1 + b.scratch ≤ max a.scratch (1 + b.scratch) := Nat.le_max_right _ _
    dsimp only [lowerExp, FStmt.WF, FExp.WF]
    exact ⟨iha dst (by omega) hwf.1, ihb (dst + 1) (by omega) hwf.2, by omega, by omega, by omega⟩
  | shift sh a n iha =>
    have ha := SExp.scratch_pos a
    simp only [SExp.scratch] at hdst
    dsimp only [lowerExp, FStmt.WF, FExp.WF]
    exact ⟨iha dst hdst hwf.2, by omega, hwf.1, by omega⟩

theorem lowerStmt_wf (L L' : Layout) (be : Bool) (p : SStmt) (base : Nat)
    (hnv : L.nvars ≤ L'.nvars) (hbase : base + p.scratch ≤ L'.nvars) (hwf : p.WF L) :
    (lowerStmt be base p).WF L' := by
  induction p generalizing base with
  | skip => trivial
  | assign i e =>
    have he := SExp.scratch_pos e
    simp only [SStmt.scratch] at hbase
    dsimp only [lowerStmt, FStmt.WF, FExp.WF]
    exact ⟨lowerExp_wf L L' be e base hnv hbase hwf.2, Nat.lt_of_lt_of_le hwf.1 hnv, by omega⟩
  | store a v =>
    simp only [SStmt.scratch] at hbase
    have ha := SExp.scratch_pos a
    have hv := SExp.scratch_pos v
    have h1 : a.scratch ≤ max a.scratch (1 + v.scratch) := Nat.le_max_left _ _
    have h2 : 1 + v.scratch ≤ max a.scratch (1 + v.scratch) := Nat.le_max_right _ _
    dsimp only [lowerStmt, FStmt.WF, FExp.WF]
    exact ⟨lowerExp_wf L L' be a base hnv (by omega) hwf.1,
      lowerExp_wf L L' be v (base + 1) hnv (by omega) hwf.2, by omega, by omega⟩
  | storeByte a v =>
    simp only [SStmt.scratch] at hbase
    have h3 : 3 ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_max_left _ _
    have h12 : max a.scratch (1 + v.scratch) ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_max_right _ _
    have h1 : a.scratch ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_trans (Nat.le_max_left _ _) h12
    have h2 : 1 + v.scratch ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_trans (Nat.le_max_right _ _) h12
    dsimp only [lowerStmt, FStmt.WF, FExp.WF]
    exact ⟨lowerExp_wf L L' be a base hnv (by omega) hwf.1,
      lowerExp_wf L L' be v (base + 1) hnv (by omega) hwf.2,
      ⟨by omega, ⟨by omega, trivial⟩⟩,
      ⟨⟨by omega, trivial⟩, patchByteE_wf L' be base (base + 1) (base + 2) (by omega) (by omega) (by omega)⟩⟩
  | store32 a v =>
    simp only [SStmt.scratch] at hbase
    have h3 : 3 ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_max_left _ _
    have h12 : max a.scratch (1 + v.scratch) ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_max_right _ _
    have h1 : a.scratch ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_trans (Nat.le_max_left _ _) h12
    have h2 : 1 + v.scratch ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_trans (Nat.le_max_right _ _) h12
    dsimp only [lowerStmt, checkAlign4, FStmt.WF, FExp.WF]
    exact ⟨lowerExp_wf L L' be a base hnv (by omega) hwf.1,
      lowerExp_wf L L' be v (base + 1) hnv (by omega) hwf.2,
      ⟨⟨⟨by omega, trivial⟩, ⟨trivial, trivial⟩, trivial⟩,
        ⟨⟨by omega, ⟨by omega, trivial⟩⟩,
          ⟨⟨by omega, trivial⟩, patch32E_wf L' be base (base + 1) (base + 2) (by omega) (by omega) (by omega)⟩⟩⟩⟩
  | seq a b iha ihb =>
    simp only [SStmt.scratch] at hbase
    have h1 : a.scratch ≤ max a.scratch b.scratch := Nat.le_max_left _ _
    have h2 : b.scratch ≤ max a.scratch b.scratch := Nat.le_max_right _ _
    exact ⟨iha base (by omega) hwf.1, ihb base (by omega) hwf.2⟩
  | ite c t e iht ihe =>
    simp only [SStmt.scratch] at hbase
    have hc := SExp.scratch_pos c
    have h1 : c.scratch ≤ max c.scratch (max t.scratch e.scratch) := Nat.le_max_left _ _
    have h23 : max t.scratch e.scratch ≤ max c.scratch (max t.scratch e.scratch) := Nat.le_max_right _ _
    have h2 : t.scratch ≤ max c.scratch (max t.scratch e.scratch) := Nat.le_trans (Nat.le_max_left _ _) h23
    have h3 : e.scratch ≤ max c.scratch (max t.scratch e.scratch) := Nat.le_trans (Nat.le_max_right _ _) h23
    dsimp only [lowerStmt, FStmt.WF, FExp.WF]
    exact ⟨lowerExp_wf L L' be c base hnv (by omega) hwf.1,
      by omega, iht base (by omega) hwf.2.1, ihe base (by omega) hwf.2.2⟩
  | «while» n c b ihb =>
    simp only [SStmt.scratch] at hbase
    have hc := SExp.scratch_pos c
    have h1 : c.scratch ≤ max c.scratch (1 + b.scratch) := Nat.le_max_left _ _
    have h2 : 1 + b.scratch ≤ max c.scratch (1 + b.scratch) := Nat.le_max_right _ _
    dsimp only [lowerStmt, FStmt.WF, FExp.WF]
    exact ⟨lowerExp_wf L L' be c base hnv (by omega) hwf.1,
      by omega, ihb (base + 1) (by omega) hwf.2, lowerExp_wf L L' be c base hnv (by omega) hwf.1⟩

theorem lowerExp_boundsWord (be : Bool) (dst : Nat) : ∀ e : SExp, (lowerExp be dst e).BoundsWord
  | .const _ | .var _ => trivial
  | .load a | .shift _ a _ => ⟨lowerExp_boundsWord be dst a, trivial⟩
  | .loadByte a => ⟨lowerExp_boundsWord be dst a, trivial, trivial⟩
  | .load32 a => ⟨lowerExp_boundsWord be dst a, ⟨⟨by decide, trivial⟩, trivial⟩, trivial, trivial⟩
  | .op _ a b | .mul a b | .cmp _ a b =>
    ⟨lowerExp_boundsWord be dst a, lowerExp_boundsWord be (dst + 1) b, trivial⟩

theorem lowerStmt_boundsWord (be : Bool) (base : Nat) :
    ∀ p : SStmt, p.BoundsWord → (lowerStmt be base p).BoundsWord
  | .skip, _ => trivial
  | .assign _ e, _ => ⟨lowerExp_boundsWord be base e, trivial⟩
  | .store a v, _ => ⟨lowerExp_boundsWord be base a, lowerExp_boundsWord be (base + 1) v, trivial⟩
  | .storeByte a v, _ =>
    ⟨lowerExp_boundsWord be base a, lowerExp_boundsWord be (base + 1) v, trivial, trivial⟩
  | .store32 a v, _ =>
    ⟨lowerExp_boundsWord be base a, lowerExp_boundsWord be (base + 1) v,
      ⟨⟨by decide, trivial⟩, trivial⟩, trivial, trivial⟩
  | .seq a b, h => ⟨lowerStmt_boundsWord be base a h.1, lowerStmt_boundsWord be base b h.2⟩
  | .ite c t e, h =>
    ⟨lowerExp_boundsWord be base c, lowerStmt_boundsWord be base t h.1,
      lowerStmt_boundsWord be base e h.2⟩
  | .while _ c b, h =>
    ⟨lowerExp_boundsWord be base c, h.1, lowerStmt_boundsWord be (base + 1) b h.2,
      lowerExp_boundsWord be base c⟩

/-! ## Evaluation of the `FExp` bit-manipulation macros -/

private theorem extractByteE_eval (L : Layout) (m : MSt) (be : Bool) (ta tw : Nat) :
    (extractByteE be ta tw).eval L m = (extractByteWord be (m.vars.getD ta 0) (m.vars.getD tw 0), true) := by
  simp only [extractByteE, extractByteWord, eqMaskE, eqMask, FExp.eval, binopW, shiftW, Bool.and_true]

private theorem patchByteE_eval (L : Layout) (m : MSt) (be : Bool) (ta tv tw : Nat) :
    (patchByteE be ta tv tw).eval L m =
      (patchByteWord be (m.vars.getD ta 0) (m.vars.getD tv 0) (m.vars.getD tw 0), true) := by
  simp only [patchByteE, patchByteWord, eqMaskE, eqMask, FExp.eval, binopW, shiftW, Bool.and_true]

private theorem extract32E_eval (L : Layout) (m : MSt) (be : Bool) (ta tw : Nat) :
    (extract32E be ta tw).eval L m =
      (extract32Word be (m.vars.getD ta 0) (m.vars.getD tw 0), true) := by
  unfold extract32E extract32Word
  cases be <;>
    simp only [Bool.false_eq_true, ↓reduceIte, eqMaskE, eqMask, FExp.eval, binopW, shiftW, Bool.and_true]

private theorem patch32E_eval (L : Layout) (m : MSt) (be : Bool) (ta tv tw : Nat) :
    (patch32E be ta tv tw).eval L m =
      (patch32Word be (m.vars.getD ta 0) (m.vars.getD tv 0) (m.vars.getD tw 0), true) := by
  unfold patch32E patch32Word
  cases be <;>
    simp only [Bool.false_eq_true, ↓reduceIte, eqMaskE, eqMask, FExp.eval, binopW, shiftW, Bool.and_true]

private theorem checkAlign4_run (L : Layout) (ta : Nat) (s : MSt) :
    mexec L (checkAlign4 ta) true s =
      { s with ok := s.ok && ((s.vars.getD ta 0).toNat % 4 == 0) } := by
  unfold checkAlign4
  by_cases h4 : (s.vars.getD ta 0).toNat % 4 = 0
  · have hz : ((FExp.cmp .NotTest (.var ta) (.const 3#64)).eval L s).1 = 0 := by
      have h0 : s.vars.getD ta 0#64 &&& 3#64 = 0#64 := (and_three_eq_zero_iff (s.vars.getD ta 0)).mpr h4
      show boolWord ((s.vars.getD ta 0#64 &&& 3#64) != 0#64) = 0#64
      rw [h0]; rfl
    rw [mexec_ite_zero L _ _ _ s hz]
    simp only [mexec, FExp.eval, h4, beq_self_eq_true, Bool.and_true]
  · have hnz : ((FExp.cmp .NotTest (.var ta) (.const 3#64)).eval L s).1 ≠ 0 := by
      have hne : (s.vars.getD ta 0#64 &&& 3#64) ≠ 0#64 := fun h =>
        h4 ((and_three_eq_zero_iff (s.vars.getD ta 0)).mp h)
      have hb : ((s.vars.getD ta 0#64 &&& 3#64) != 0#64) = true := bne_iff_ne.mpr hne
      show boolWord ((s.vars.getD ta 0#64 &&& 3#64) != 0#64) ≠ 0#64
      rw [hb]; decide
    rw [mexec_ite_nonzero L _ _ _ s hnz]
    have h4f : ((s.vars.getD ta 0).toNat % 4 == 0) = false := by simpa using h4
    simp only [mexec, mloop, FExp.eval, Bool.and_true, Bool.not_true, Bool.false_or, h4f,
      show (1#64 == (0 : Word)) = false by decide, Bool.and_false]

/-! ## Soundness of `lowerExp` and `lowerStmt` against `Crep.evaluate` -/

private theorem getD_set_self' (l : List Word) (i : Nat) (x : Word) (h : i < l.length) :
    (l.set i x).getD i 0 = x := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_set_ne' (l : List Word) (i j : Nat) (x : Word) (h : j ≠ i) :
    (l.set i x).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h.symm]

private theorem mexec_ok_mono' (L : Layout) : ∀ (p : FStmt) (en : Bool) (s : MSt),
    (mexec L p en s).ok = true → s.ok = true
  | .skip, _, _, h => h
  | .assign _ _, _, s, h => by
    simp only [mexec, Bool.and_eq_true] at h; exact h.1
  | .store _ _, _, s, h => by
    simp only [mexec, Bool.and_eq_true] at h; exact h.1
  | .seq a b, en, s, h => mexec_ok_mono' L a en s (mexec_ok_mono' L b en _ h)
  | .ite c t e, en, s, h => by
    have h1 := mexec_ok_mono' L t _ _ (mexec_ok_mono' L e _ _ h)
    simp only [Bool.and_eq_true] at h1; exact h1.1
  | .while n c b, en, s, h => by
    induction n generalizing en s with
    | zero => simp only [mexec, mloop, Bool.and_eq_true] at h; exact h.1
    | succ n ih =>
      simp only [mexec, mloop] at h
      have h1 := mexec_ok_mono' L b _ _ (ih _ _ h)
      simp only [Bool.and_eq_true] at h1; exact h1.1.1

private theorem dropScratch_congr (nv : Nat) {s1 s2 : MSt}
    (hlen1 : nv ≤ s1.vars.length) (hlen2 : nv ≤ s2.vars.length)
    (hvars : ∀ i < nv, s1.vars.getD i 0 = s2.vars.getD i 0)
    (hmem : s1.mem = s2.mem) (hclk : s1.clock = s2.clock) (amb : CrepState) (base : Word) :
    (dropScratch nv s1).toCrep amb base = (dropScratch nv s2).toCrep amb base := by
  have hv : s1.vars.take nv = s2.vars.take nv := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hlen1, Nat.min_eq_left hlen2]
    · intro i h1 _
      simp only [List.length_take, Nat.min_eq_left hlen1] at h1
      have := hvars i h1
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le h1 hlen1),
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le h1 hlen2), Option.getD_some] at this
      simpa using this
  simp [MSt.toCrep, dropScratch, hv, hmem, hclk]

private theorem lowerExp_sound (L L' : Layout) (amb : CrepState) (be : Bool)
    (hbe : amb.be = be) (hbase : L'.base = L.base) (hnv : L.nvars ≤ L'.nvars) :
    ∀ (e : SExp) (dst : Nat) (s : MSt),
      e.WF L → L.nvars ≤ dst → dst + e.scratch ≤ L'.nvars → s.Shaped L' →
      (mexec L' (lowerExp be dst e) true s).ok = true →
      let s' := mexec L' (lowerExp be dst e) true s
      s'.mem = s.mem ∧ s'.clock = s.clock ∧
      (∀ i < dst, s'.vars.getD i 0 = s.vars.getD i 0) ∧
      Crep.eval ((dropScratch L.nvars s).toCrep amb L.base) e.toCrep =
        some (.Word (s'.vars.getD dst 0)) := by
  intro e
  induction e with
  | const w =>
    intro dst s _ _ hdst hs _
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro i hi
      simp only [lowerExp, mexec, ↓reduceIte]
      exact getD_set_ne' s.vars dst i _ (by omega)
    · simp only [SExp.toCrep, Crep.eval, lowerExp, mexec, ↓reduceIte, FExp.eval]
      rw [getD_set_self' _ dst w (by simp [SExp.scratch] at hdst; rw [hs.1]; omega)]
  | var i =>
    intro dst s hwf hld hdst hs _
    have hiL : i < L.nvars := hwf
    have htake : (dropScratch L.nvars s).vars.length = L.nvars := by
      simp [dropScratch, hs.1, Nat.min_eq_left hnv]
    have hlk : lookup i ((dropScratch L.nvars s).toCrep amb L.base).locals =
        some (.Word (s.vars.getD i 0)) := by
      have := lookup_var amb L.base (dropScratch L.nvars s) i (by rw [htake]; exact hiL)
      rw [this]
      congr 2
      simp only [dropScratch, List.getD_eq_getElem?_getD, List.getElem?_take, hiL, ↓reduceIte]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro j hj
      simp only [lowerExp, mexec, ↓reduceIte]
      exact getD_set_ne' s.vars dst j _ (by omega)
    · simp only [SExp.toCrep, Crep.eval, hlk, lowerExp, mexec, ↓reduceIte, FExp.eval]
      rw [getD_set_self' _ dst _ (by simp [SExp.scratch] at hdst; rw [hs.1]; omega)]
  | load a iha =>
    intro dst s hwf hld hdst hs hok
    have haPos := SExp.scratch_pos a
    simp only [SExp.scratch] at hdst
    simp only [lowerExp, mexec] at hok ⊢
    have hoka := mexec_ok_mono' L' (.assign dst (.load (.var dst))) true _ hok
    obtain ⟨hmA, hcA, hvA, heA⟩ := iha dst s hwf hld hdst hs hoka
    let sa := mexec L' (lowerExp be dst a) true s
    have hsa : sa.Shaped L' := mexec_shaped L' _ true s hs
    have hokL : (sa.ok && (selLoad sa.mem L'.base (sa.vars.getD dst 0)).2) = true := by
      simpa [sa, mexec, FExp.eval] using hok
    simp only [Bool.and_eq_true] at hokL
    have hml : memLoadWord ((dropScratch L.nvars s).toCrep amb L.base).memaddrs
        ((dropScratch L.nvars s).toCrep amb L.base).memory (sa.vars.getD dst 0) =
        some (.Word (selLoad s.mem L.base (sa.vars.getD dst 0)).1) := by
      have hfd := hokL.2
      rw [hmA, hbase] at hfd
      have hct : (addrsFrom L.base s.mem.length).contains (sa.vars.getD dst 0) = true := by
        rw [contains_addrsFrom]; exact hfd
      simp only [memLoadWord, MSt.toCrep, dropScratch, hct, ↓reduceIte, lookup_memFrom, hfd]
    refine ⟨hmA, hcA, fun i hi => ?_, ?_⟩
    · simp only [mexec, ↓reduceIte]
      rw [getD_set_ne' _ dst i _ (by omega)]
      exact hvA i hi
    · rw [SExp.toCrep, Crep.eval, heA]
      dsimp only [sa] at hml
      simp only [Bind.bind, Option.bind, hml]
      simp only [mexec, ↓reduceIte, FExp.eval]
      rw [getD_set_self' _ dst _ (by rw [hsa.1]; omega), hmA, hbase]
  | loadByte a iha =>
    intro dst s hwf hld hdst hs hok
    simp only [SExp.scratch] at hdst
    have h1 : a.scratch ≤ max a.scratch 2 := Nat.le_max_left _ _
    have h2 : 2 ≤ max a.scratch 2 := Nat.le_max_right _ _
    simp only [lowerExp, mexec] at hok ⊢
    have hok1 := mexec_ok_mono' L' (.assign dst (extractByteE be dst (dst + 1))) true _ hok
    have hoka := mexec_ok_mono' L' (.assign (dst + 1) (.load (.op .And (.var dst) (.const alignMask)))) true _ hok1
    obtain ⟨hmA, hcA, hvA, heA⟩ := iha dst s hwf hld (by omega) hs hoka
    let sa := mexec L' (lowerExp be dst a) true s
    have hsa : sa.Shaped L' := mexec_shaped L' _ true s hs
    have hokL : (sa.ok && (selLoad sa.mem L'.base (sa.vars.getD dst 0 &&& alignMask)).2) = true := by
      simpa [sa, mexec, FExp.eval, binopW] using hok1
    simp only [Bool.and_eq_true] at hokL
    have hml : memLoadWord ((dropScratch L.nvars s).toCrep amb L.base).memaddrs
        ((dropScratch L.nvars s).toCrep amb L.base).memory (sa.vars.getD dst 0 &&& alignMask) =
        some (.Word (selLoad s.mem L.base (sa.vars.getD dst 0 &&& alignMask)).1) := by
      have hfd := hokL.2
      rw [hmA, hbase] at hfd
      have hct : (addrsFrom L.base s.mem.length).contains (sa.vars.getD dst 0 &&& alignMask) = true := by
        rw [contains_addrsFrom]; exact hfd
      simp only [memLoadWord, MSt.toCrep, dropScratch, hct, ↓reduceIte, lookup_memFrom, hfd]
    let s1 := mexec L' (.assign (dst + 1) (.load (.op .And (.var dst) (.const alignMask)))) true sa
    have hs1 : s1.Shaped L' := mexec_shaped L' _ true sa hsa
    have hs1_dst : s1.vars.getD dst 0 = sa.vars.getD dst 0 := by
      simp only [s1, mexec, ↓reduceIte]; exact getD_set_ne' _ (dst + 1) dst _ (by omega)
    have hs1_w : s1.vars.getD (dst + 1) 0 = (selLoad s.mem L.base (sa.vars.getD dst 0 &&& alignMask)).1 := by
      simp only [s1, mexec, ↓reduceIte, FExp.eval, binopW]
      rw [getD_set_self' _ (dst + 1) _ (by rw [hsa.1]; omega), hmA, hbase]
    refine ⟨hmA, hcA, fun i hi => ?_, ?_⟩
    · simp only [mexec, ↓reduceIte]
      rw [getD_set_ne' _ dst i _ (by omega), getD_set_ne' _ (dst + 1) i _ (by omega)]
      exact hvA i hi
    · simp only [SExp.toCrep, Crep.eval, heA, Bind.bind, Option.bind]
      have hmb := memLoadByte_eq_extract
        ((dropScratch L.nvars s).toCrep amb L.base).memaddrs
        ((dropScratch L.nvars s).toCrep amb L.base).memory be (sa.vars.getD dst 0)
      rw [hml] at hmb
      simp only [Option.map_some] at hmb
      have hbe' : ((dropScratch L.nvars s).toCrep amb L.base).be = be := hbe
      rw [hbe']
      cases hmb0 : memLoadByte ((dropScratch L.nvars s).toCrep amb L.base).memaddrs
          ((dropScratch L.nvars s).toCrep amb L.base).memory be (sa.vars.getD dst 0) with
      | none => rw [hmb0] at hmb; cases hmb
      | some b8 =>
        rw [hmb0] at hmb
        simp only [Option.map_some, Option.some.injEq, WordLab.Word.injEq] at hmb
        simp only [Option.some.injEq, WordLab.Word.injEq]
        rw [hmb]
        show _ = (mexec L' (.assign dst (extractByteE be dst (dst + 1))) true s1).vars.getD dst 0
        simp only [mexec, ↓reduceIte, extractByteE_eval, hs1_dst, hs1_w]
        rw [getD_set_self' _ dst _ (by rw [hs1.1]; omega)]
  | load32 a iha =>
    intro dst s hwf hld hdst hs hok
    simp only [SExp.scratch] at hdst
    have h1 : a.scratch ≤ max a.scratch 2 := Nat.le_max_left _ _
    have h2 : 2 ≤ max a.scratch 2 := Nat.le_max_right _ _
    simp only [lowerExp, mexec] at hok ⊢
    have hok2 := mexec_ok_mono' L' (.assign dst (extract32E be dst (dst + 1))) true _ hok
    have hok1 := mexec_ok_mono' L' (.assign (dst + 1) (.load (.op .And (.var dst) (.const alignMask)))) true _ hok2
    have hoka := mexec_ok_mono' L' (checkAlign4 dst) true _ hok1
    obtain ⟨hmA, hcA, hvA, heA⟩ := iha dst s hwf hld (by omega) hs hoka
    let sa := mexec L' (lowerExp be dst a) true s
    have hsa : sa.Shaped L' := mexec_shaped L' _ true s hs
    have hcal : mexec L' (checkAlign4 dst) true sa =
        { sa with ok := sa.ok && ((sa.vars.getD dst 0).toNat % 4 == 0) } := checkAlign4_run L' dst sa
    rw [hcal] at hok1 hok2 hok ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hok1
    have h4 : (sa.vars.getD dst 0).toNat % 4 = 0 := hok1.2
    have hokL : (sa.ok && ((sa.vars.getD dst 0).toNat % 4 == 0) &&
        (selLoad sa.mem L'.base (sa.vars.getD dst 0 &&& alignMask)).2) = true := by
      simpa [sa, mexec, FExp.eval, binopW] using hok2
    simp only [Bool.and_eq_true] at hokL
    have hml : memLoadWord ((dropScratch L.nvars s).toCrep amb L.base).memaddrs
        ((dropScratch L.nvars s).toCrep amb L.base).memory (sa.vars.getD dst 0 &&& alignMask) =
        some (.Word (selLoad s.mem L.base (sa.vars.getD dst 0 &&& alignMask)).1) := by
      have hfd := hokL.2
      rw [hmA, hbase] at hfd
      have hct : (addrsFrom L.base s.mem.length).contains (sa.vars.getD dst 0 &&& alignMask) = true := by
        rw [contains_addrsFrom]; exact hfd
      simp only [memLoadWord, MSt.toCrep, dropScratch, hct, ↓reduceIte, lookup_memFrom, hfd]
    let sa' : MSt := { sa with ok := sa.ok && ((sa.vars.getD dst 0).toNat % 4 == 0) }
    let s1 := mexec L' (.assign (dst + 1) (.load (.op .And (.var dst) (.const alignMask)))) true sa'
    have hs1 : s1.Shaped L' := mexec_shaped L' _ true sa' hsa
    have hs1_dst : s1.vars.getD dst 0 = sa.vars.getD dst 0 := by
      simp only [s1, sa', mexec, ↓reduceIte]; exact getD_set_ne' _ (dst + 1) dst _ (by omega)
    have hs1_w : s1.vars.getD (dst + 1) 0 = (selLoad s.mem L.base (sa.vars.getD dst 0 &&& alignMask)).1 := by
      simp only [s1, sa', mexec, ↓reduceIte, FExp.eval, binopW]
      rw [getD_set_self' _ (dst + 1) _ (by rw [hsa.1]; omega), hmA, hbase]
    refine ⟨hmA, hcA, fun i hi => ?_, ?_⟩
    · simp only [mexec, ↓reduceIte]
      rw [getD_set_ne' _ dst i _ (by omega), getD_set_ne' _ (dst + 1) i _ (by omega)]
      exact hvA i hi
    · simp only [SExp.toCrep, Crep.eval, heA, Bind.bind, Option.bind]
      have hm32 := memLoad32_eq_extract
        ((dropScratch L.nvars s).toCrep amb L.base).memaddrs
        ((dropScratch L.nvars s).toCrep amb L.base).memory be (sa.vars.getD dst 0)
      simp only [h4, beq_self_eq_true, ↓reduceIte, hml, Option.map_some] at hm32
      have hbe' : ((dropScratch L.nvars s).toCrep amb L.base).be = be := hbe
      rw [hbe']
      cases h32 : memLoad32 ((dropScratch L.nvars s).toCrep amb L.base).memaddrs
          ((dropScratch L.nvars s).toCrep amb L.base).memory be (sa.vars.getD dst 0) with
      | none => rw [h32] at hm32; cases hm32
      | some w32 =>
        rw [h32] at hm32
        simp only [Option.map_some, Option.some.injEq, WordLab.Word.injEq] at hm32
        simp only [Option.some.injEq, WordLab.Word.injEq]
        rw [hm32]
        show _ = (mexec L' (.assign dst (extract32E be dst (dst + 1))) true s1).vars.getD dst 0
        simp only [mexec, ↓reduceIte, extract32E_eval, hs1_dst, hs1_w]
        rw [getD_set_self' _ dst _ (by rw [hs1.1]; omega)]
  | op o a b iha ihb =>
    intro dst s hwf hld hdst hs hok
    have haPos := SExp.scratch_pos a
    have hbPos := SExp.scratch_pos b
    simp only [SExp.scratch] at hdst
    have h1 : a.scratch ≤ max a.scratch (1 + b.scratch) := Nat.le_max_left _ _
    have h2 : 1 + b.scratch ≤ max a.scratch (1 + b.scratch) := Nat.le_max_right _ _
    simp only [lowerExp, mexec] at hok ⊢
    have hokB := mexec_ok_mono' L' (.assign dst (.op o (.var dst) (.var (dst + 1)))) true _ hok
    have hokA := mexec_ok_mono' L' (lowerExp be (dst + 1) b) true _ hokB
    obtain ⟨hmA, hcA, hvA, heA⟩ := iha dst s hwf.1 hld (by omega) hs hokA
    let sa := mexec L' (lowerExp be dst a) true s
    have hsa : sa.Shaped L' := mexec_shaped L' _ true s hs
    obtain ⟨hmB, hcB, hvB, heB⟩ := ihb (dst + 1) sa hwf.2 (by omega) (by omega) hsa hokB
    have hdrop : (dropScratch L.nvars sa).toCrep amb L.base =
        (dropScratch L.nvars s).toCrep amb L.base :=
      dropScratch_congr L.nvars (by rw [hsa.1]; omega) (by rw [hs.1]; omega)
        (fun i hi => hvA i (by omega)) hmA hcA amb L.base
    rw [hdrop] at heB
    have hsb : (mexec L' (lowerExp be (dst + 1) b) true sa).Shaped L' := mexec_shaped L' _ true sa hsa
    have hdstB : (mexec L' (lowerExp be (dst + 1) b) true sa).vars.getD dst 0 = sa.vars.getD dst 0 :=
      hvB dst (by omega)
    refine ⟨hmB.trans hmA, hcB.trans hcA, fun i hi => ?_, ?_⟩
    · simp only [mexec, ↓reduceIte]
      rw [getD_set_ne' _ dst i _ (by omega), hvB i (by omega), hvA i hi]
    · rw [SExp.toCrep, Crep.eval, Crep.evalList, heA]
      simp only [Bind.bind, Option.bind]
      rw [Crep.evalList, heB]
      simp only [Bind.bind, Option.bind]
      rw [Crep.evalList]
      simp only [Bind.bind, Option.bind, List.map_cons, List.map_nil]
      have hwop : wordOp o [sa.vars.getD dst 0,
          (mexec L' (lowerExp be (dst + 1) b) true sa).vars.getD (dst + 1) 0] =
          some (binopW o (sa.vars.getD dst 0)
            ((mexec L' (lowerExp be (dst + 1) b) true sa).vars.getD (dst + 1) 0)) := by
        cases o with
        | Add => simp [wordOp, binopW]
        | Sub => rfl
        | And =>
          simp only [wordOp, binopW, List.foldr_cons, List.foldr_nil,
            show BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
        | Or => simp [wordOp, binopW]
        | Xor => simp [wordOp, binopW]
      dsimp only [sa] at hwop hdstB
      rw [hwop]
      simp only [Option.some.injEq, WordLab.Word.injEq]
      simp only [mexec, ↓reduceIte, FExp.eval, hdstB]
      rw [getD_set_self' _ dst _ (by rw [hsb.1]; omega)]
  | mul a b iha ihb =>
    intro dst s hwf hld hdst hs hok
    have haPos := SExp.scratch_pos a
    have hbPos := SExp.scratch_pos b
    simp only [SExp.scratch] at hdst
    have h1 : a.scratch ≤ max a.scratch (1 + b.scratch) := Nat.le_max_left _ _
    have h2 : 1 + b.scratch ≤ max a.scratch (1 + b.scratch) := Nat.le_max_right _ _
    simp only [lowerExp, mexec] at hok ⊢
    have hokB := mexec_ok_mono' L' (.assign dst (.mul (.var dst) (.var (dst + 1)))) true _ hok
    have hokA := mexec_ok_mono' L' (lowerExp be (dst + 1) b) true _ hokB
    obtain ⟨hmA, hcA, hvA, heA⟩ := iha dst s hwf.1 hld (by omega) hs hokA
    let sa := mexec L' (lowerExp be dst a) true s
    have hsa : sa.Shaped L' := mexec_shaped L' _ true s hs
    obtain ⟨hmB, hcB, hvB, heB⟩ := ihb (dst + 1) sa hwf.2 (by omega) (by omega) hsa hokB
    have hdrop : (dropScratch L.nvars sa).toCrep amb L.base =
        (dropScratch L.nvars s).toCrep amb L.base :=
      dropScratch_congr L.nvars (by rw [hsa.1]; omega) (by rw [hs.1]; omega)
        (fun i hi => hvA i (by omega)) hmA hcA amb L.base
    rw [hdrop] at heB
    have hsb : (mexec L' (lowerExp be (dst + 1) b) true sa).Shaped L' := mexec_shaped L' _ true sa hsa
    have hdstB : (mexec L' (lowerExp be (dst + 1) b) true sa).vars.getD dst 0 = sa.vars.getD dst 0 :=
      hvB dst (by omega)
    refine ⟨hmB.trans hmA, hcB.trans hcA, fun i hi => ?_, ?_⟩
    · simp only [mexec, ↓reduceIte]
      rw [getD_set_ne' _ dst i _ (by omega), hvB i (by omega), hvA i hi]
    · rw [SExp.toCrep, Crep.eval, Crep.evalList, heA]
      simp only [Bind.bind, Option.bind]
      rw [Crep.evalList, heB]
      simp only [Bind.bind, Option.bind]
      rw [Crep.evalList]
      simp only [Bind.bind, Option.bind, List.map_cons, List.map_nil, wordMul]
      dsimp only [sa] at hdstB
      simp only [mexec, ↓reduceIte, FExp.eval, hdstB]
      rw [getD_set_self' _ dst _ (by rw [hsb.1]; omega)]
  | cmp c a b iha ihb =>
    intro dst s hwf hld hdst hs hok
    have haPos := SExp.scratch_pos a
    have hbPos := SExp.scratch_pos b
    simp only [SExp.scratch] at hdst
    have h1 : a.scratch ≤ max a.scratch (1 + b.scratch) := Nat.le_max_left _ _
    have h2 : 1 + b.scratch ≤ max a.scratch (1 + b.scratch) := Nat.le_max_right _ _
    simp only [lowerExp, mexec] at hok ⊢
    have hokB := mexec_ok_mono' L' (.assign dst (.cmp c (.var dst) (.var (dst + 1)))) true _ hok
    have hokA := mexec_ok_mono' L' (lowerExp be (dst + 1) b) true _ hokB
    obtain ⟨hmA, hcA, hvA, heA⟩ := iha dst s hwf.1 hld (by omega) hs hokA
    let sa := mexec L' (lowerExp be dst a) true s
    have hsa : sa.Shaped L' := mexec_shaped L' _ true s hs
    obtain ⟨hmB, hcB, hvB, heB⟩ := ihb (dst + 1) sa hwf.2 (by omega) (by omega) hsa hokB
    have hdrop : (dropScratch L.nvars sa).toCrep amb L.base =
        (dropScratch L.nvars s).toCrep amb L.base :=
      dropScratch_congr L.nvars (by rw [hsa.1]; omega) (by rw [hs.1]; omega)
        (fun i hi => hvA i (by omega)) hmA hcA amb L.base
    rw [hdrop] at heB
    have hsb : (mexec L' (lowerExp be (dst + 1) b) true sa).Shaped L' := mexec_shaped L' _ true sa hsa
    have hdstB : (mexec L' (lowerExp be (dst + 1) b) true sa).vars.getD dst 0 = sa.vars.getD dst 0 :=
      hvB dst (by omega)
    refine ⟨hmB.trans hmA, hcB.trans hcA, fun i hi => ?_, ?_⟩
    · simp only [mexec, ↓reduceIte]
      rw [getD_set_ne' _ dst i _ (by omega), hvB i (by omega), hvA i hi]
    · rw [SExp.toCrep, Crep.eval, heA]
      simp only [Bind.bind, Option.bind, heB]
      dsimp only [sa] at hdstB
      simp only [mexec, ↓reduceIte, FExp.eval, hdstB]
      rw [getD_set_self' _ dst _ (by rw [hsb.1]; omega)]
  | shift sh a n iha =>
    intro dst s hwf hld hdst hs hok
    have haPos := SExp.scratch_pos a
    simp only [SExp.scratch] at hdst
    simp only [lowerExp, mexec] at hok ⊢
    have hokA := mexec_ok_mono' L' (.assign dst (.shift sh (.var dst) n)) true _ hok
    obtain ⟨hmA, hcA, hvA, heA⟩ := iha dst s hwf.2 hld hdst hs hokA
    let sa := mexec L' (lowerExp be dst a) true s
    have hsa : sa.Shaped L' := mexec_shaped L' _ true s hs
    have hsh : wordShift sh (sa.vars.getD dst 0) n = some (shiftW sh (sa.vars.getD dst 0) n) := by
      unfold wordShift shiftW
      have hge : (n != 0 && decide (n ≥ 64)) = false := by
        simp [show ¬ (n ≥ 64) by have := hwf.1; omega]
      simp only [hge, Bool.false_eq_true, ↓reduceIte]
      cases sh <;> rfl
    refine ⟨hmA, hcA, fun i hi => ?_, ?_⟩
    · simp only [mexec, ↓reduceIte]
      rw [getD_set_ne' _ dst i _ (by omega)]
      exact hvA i hi
    · rw [SExp.toCrep, Crep.eval, heA]
      dsimp only [sa] at hsh
      simp only [Bind.bind, Option.bind, hsh]
      simp only [mexec, ↓reduceIte, FExp.eval]
      rw [getD_set_self' _ dst _ (by rw [hsa.1]; omega)]

private theorem memFrom_selStore (base : Word) (m : List Word) (a v : Word)
    (hf : (selLoad m base a).2 = true) :
    memStoreWord (addrsFrom base m.length) (memFrom base m) a (.Word v) =
      some (memFrom base (selStore true m base a v)) := by
  have hct : (addrsFrom base m.length).contains a = true := by
    rw [contains_addrsFrom]; exact hf
  unfold memStoreWord
  rw [hct]
  simp only [↓reduceIte]
  rw [insert_memFrom m base a v hf]

private theorem mloop_subword_sound (L L' : Layout) (amb : CrepState) (be : Bool)
    (hbe : amb.be = be) (hbase : L'.base = L.base) (hnv : L.nvars ≤ L'.nvars)
    (c : SExp) (b : SStmt) (base : Nat)
    (hcwf : c.WF L) (hld : L.nvars ≤ base) (hcdst : base + c.scratch ≤ L'.nvars)
    (ihb : ∀ (s : MSt), s.Shaped L' → (mexec L' (lowerStmt be (base + 1) b) true s).ok = true →
      Crep.evaluate b.toCrep ((dropScratch L.nvars s).toCrep amb L.base) =
        .ok (none, (dropScratch L.nvars (mexec L' (lowerStmt be (base + 1) b) true s)).toCrep amb L.base) ∧
      (mexec L' (lowerStmt be (base + 1) b) true s).clock.toNat ≤ s.clock.toNat ∧
      ∀ i, L.nvars ≤ i → i < base + 1 →
        (mexec L' (lowerStmt be (base + 1) b) true s).vars.getD i 0 = s.vars.getD i 0) :
    ∀ (n : Nat) (s : MSt),
      s.Shaped L' →
      Crep.eval ((dropScratch L.nvars s).toCrep amb L.base) c.toCrep =
        some (.Word (s.vars.getD base 0)) →
      (mloop L' (.var base) (mexec L' (.seq (lowerStmt be (base + 1) b) (lowerExp be base c))) n true s).ok = true →
      Crep.evaluate (.While c.toCrep b.toCrep) ((dropScratch L.nvars s).toCrep amb L.base) =
        .ok (none, (dropScratch L.nvars
          (mloop L' (.var base) (mexec L' (.seq (lowerStmt be (base + 1) b) (lowerExp be base c))) n true s)).toCrep amb L.base) ∧
      (mloop L' (.var base) (mexec L' (.seq (lowerStmt be (base + 1) b) (lowerExp be base c))) n true s).clock.toNat ≤ s.clock.toNat := by
  intro n
  induction n with
  | zero =>
    intro s hs hev hok
    simp only [mloop, FExp.eval, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok
    rw [evaluate_while, hev, hok.2.2]
    simp [mloop, MSt.toCrep, dropScratch]
  | succ n ih =>
    intro s hs hev hok
    by_cases hz : s.vars.getD base 0 = 0
    · have hz' : ((FExp.var base).eval L' s).1 = 0 := by simpa [FExp.eval] using hz
      rw [mloop_succ_exit L' (.var base) _ (mexec_disabled L' _) n s hz'] at hok ⊢
      rw [evaluate_while, hev, hz]
      simp [MSt.toCrep, dropScratch]
    · have hz' : ((FExp.var base).eval L' s).1 ≠ 0 := by simpa [FExp.eval] using hz
      rw [mloop_succ_live L' (.var base) _ n s hz'] at hok ⊢
      let s1 : MSt := { s with ok := s.ok && true && (s.clock != 0), clock := s.clock - 1 }
      have hokBody : (mexec L' (.seq (lowerStmt be (base + 1) b) (lowerExp be base c)) true s1).ok = true := by
        have hstep : ∀ (k : Nat) (en : Bool) (st : MSt),
            (mloop L' (.var base) (mexec L' (.seq (lowerStmt be (base + 1) b) (lowerExp be base c))) k en st).ok = true →
            st.ok = true :=
          fun k en st h => mexec_ok_mono' L' (.while k (.var base) (.seq (lowerStmt be (base + 1) b) (lowerExp be base c))) en st h
        exact hstep n true _ hok
      have hokB := mexec_ok_mono' L' (lowerExp be base c) true _ hokBody
      have hok1 := mexec_ok_mono' L' (lowerStmt be (base + 1) b) true s1 hokB
      simp only [s1, Bool.and_eq_true, bne_iff_ne] at hok1
      have hck : s.clock ≠ 0 := hok1.2
      have hck' : s.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
      have hcn : (((dropScratch L.nvars s).toCrep amb L.base).clock == 0) = false := by
        simpa [MSt.toCrep, dropScratch] using hck'
      have hdec : Crep.decClock ((dropScratch L.nvars s).toCrep amb L.base) =
          (dropScratch L.nvars s1).toCrep amb L.base := by
        simpa [s1, dropScratch] using decClock_toCrep amb L.base (dropScratch L.nvars s) s1.ok hck
      obtain ⟨eb, cb, _⟩ := ihb s1 hs hokB
      let sb := mexec L' (lowerStmt be (base + 1) b) true s1
      have hsb : sb.Shaped L' := mexec_shaped L' _ true s1 hs
      obtain ⟨hmC, hcC, hvC, heC⟩ := lowerExp_sound L L' amb be hbe hbase hnv c base sb hcwf hld hcdst hsb hokBody
      let sc := mexec L' (lowerExp be base c) true sb
      have hsc : sc.Shaped L' := mexec_shaped L' _ true sb hsb
      have hsc_eq : (dropScratch L.nvars sc).toCrep amb L.base =
          (dropScratch L.nvars sb).toCrep amb L.base :=
        dropScratch_congr L.nvars (by rw [hsc.1]; omega) (by rw [hsb.1]; omega)
          (fun i hi => hvC i (by omega)) hmC hcC amb L.base
      have hevNext : Crep.eval ((dropScratch L.nvars sc).toCrep amb L.base) c.toCrep =
          some (.Word (sc.vars.getD base 0)) := by
        rw [hsc_eq]; exact heC
      obtain ⟨ew, cw⟩ := ih sc hsc hevNext hok
      have hzz : (s.vars.getD base 0 == 0) = false := by simpa using hz
      have hle1 : ((dropScratch L.nvars sb).toCrep amb L.base).clock ≤
          ((dropScratch L.nvars s1).toCrep amb L.base).clock := cb
      rw [evaluate_while, hev]
      simp only [hzz, hcn, Bool.false_eq_true, ↓reduceIte, hdec, eb]
      rw [fixClock_of_le hle1, ← hsc_eq]
      refine ⟨?_, ?_⟩
      · exact ew
      · have h1 : s1.clock.toNat = s.clock.toNat - 1 := toNat_sub_one s.clock hck
        have h2 : sb.clock.toNat ≤ s1.clock.toNat := cb
        have h3 : sc.clock.toNat = sb.clock.toNat := congrArg BitVec.toNat hcC
        exact Nat.le_trans cw (by omega)

/-- **Core soundness of subword lowering (`lowerStmt` → `Crep.evaluate`).** -/
theorem lowerStmt_sound (L L' : Layout) (amb : CrepState) (be : Bool)
    (hbe : amb.be = be) (hbase : L'.base = L.base) (hnv : L.nvars ≤ L'.nvars) :
    ∀ (p : SStmt) (base : Nat) (s : MSt),
      p.WF L → L.nvars ≤ base → base + p.scratch ≤ L'.nvars → s.Shaped L' →
      (mexec L' (lowerStmt be base p) true s).ok = true →
      Crep.evaluate p.toCrep ((dropScratch L.nvars s).toCrep amb L.base) =
        .ok (none, (dropScratch L.nvars (mexec L' (lowerStmt be base p) true s)).toCrep amb L.base) ∧
      (mexec L' (lowerStmt be base p) true s).clock.toNat ≤ s.clock.toNat ∧
      (∀ i, L.nvars ≤ i → i < base →
        (mexec L' (lowerStmt be base p) true s).vars.getD i 0 = s.vars.getD i 0) := by
  intro p
  induction p with
  | skip =>
    intro base s _ _ _ _ _
    rw [SStmt.toCrep, evaluate_skip]
    exact ⟨rfl, Nat.le_refl _, fun _ _ _ => rfl⟩
  | assign i e =>
    intro base s hwf hld hbase' hs hok
    simp only [SStmt.scratch] at hbase'
    simp only [lowerStmt, mexec] at hok ⊢
    have hokE := mexec_ok_mono' L' (.assign i (.var base)) true _ hok
    obtain ⟨hmE, hcE, hvE, heE⟩ := lowerExp_sound L L' amb be hbe hbase hnv e base s hwf.2 hld hbase' hs hokE
    let se := mexec L' (lowerExp be base e) true s
    have hse : se.Shaped L' := mexec_shaped L' _ true s hs
    have hiL : i < L.nvars := hwf.1
    have htake : (dropScratch L.nvars s).vars.length = L.nvars := by
      simp [dropScratch, hs.1, Nat.min_eq_left hnv]
    refine ⟨?_, by rw [hcE]; exact Nat.le_refl _, fun j hj1 hj2 => ?_⟩
    · simp only [SStmt.toCrep, evaluate_assign, heE,
        lookup_var amb L.base (dropScratch L.nvars s) i (by rw [htake]; exact hiL)]
      congr 2
      have hins : Pancake.insert i (WordLab.Word (se.vars.getD base 0))
          ((dropScratch L.nvars s).toCrep amb L.base).locals =
          ((dropScratch L.nvars { s with vars := s.vars.set i (se.vars.getD base 0) }).toCrep amb L.base).locals := by
        simp only [MSt.toCrep, dropScratch, List.take_set]
        simpa using insert_localsFrom (s.vars.take L.nvars) 0 i (se.vars.getD base 0)
          (by rw [List.length_take, hs.1, Nat.min_eq_left hnv]; exact hiL)
      have hleft : ({ (dropScratch L.nvars s).toCrep amb L.base with
          locals := Pancake.insert i (WordLab.Word (se.vars.getD base 0))
            ((dropScratch L.nvars s).toCrep amb L.base).locals } : CrepState) =
          (dropScratch L.nvars { s with vars := s.vars.set i (se.vars.getD base 0) }).toCrep amb L.base := by
        simp only [MSt.toCrep, dropScratch] at hins ⊢
        rw [hins]
      rw [hleft]
      apply dropScratch_congr L.nvars
      · simp [hs.1, hnv]
      · simp only [mexec, ↓reduceIte, List.length_set]; rw [hse.1]; exact hnv
      · intro k hk
        simp only [mexec, ↓reduceIte, FExp.eval]
        by_cases hki : k = i
        · subst hki
          rw [getD_set_self' _ k _ (by rw [hs.1]; omega),
            getD_set_self' _ k _ (by rw [hse.1]; omega)]
        · rw [getD_set_ne' _ i k _ hki, getD_set_ne' _ i k _ hki, hvE k (by omega)]
      · simp [mexec, hmE]
      · simp [mexec, hcE]
    · simp only [mexec, ↓reduceIte]
      rw [getD_set_ne' _ i j _ (by omega)]
      exact hvE j hj2
  | store a v =>
    intro base s hwf hld hbase' hs hok
    simp only [SStmt.scratch] at hbase'
    have h1 : a.scratch ≤ max a.scratch (1 + v.scratch) := Nat.le_max_left _ _
    have h2 : 1 + v.scratch ≤ max a.scratch (1 + v.scratch) := Nat.le_max_right _ _
    simp only [lowerStmt, mexec] at hok ⊢
    have hokV := mexec_ok_mono' L' (.store (.var base) (.var (base + 1))) true _ hok
    have hokA := mexec_ok_mono' L' (lowerExp be (base + 1) v) true _ hokV
    obtain ⟨hmA, hcA, hvA, heA⟩ := lowerExp_sound L L' amb be hbe hbase hnv a base s hwf.1 hld (by omega) hs hokA
    let sa := mexec L' (lowerExp be base a) true s
    have hsa : sa.Shaped L' := mexec_shaped L' _ true s hs
    obtain ⟨hmV, hcV, hvV, heV⟩ := lowerExp_sound L L' amb be hbe hbase hnv v (base + 1) sa hwf.2 (by omega) (by omega) hsa hokV
    let sv := mexec L' (lowerExp be (base + 1) v) true sa
    have hsv : sv.Shaped L' := mexec_shaped L' _ true sa hsa
    have hdropA : (dropScratch L.nvars sa).toCrep amb L.base =
        (dropScratch L.nvars s).toCrep amb L.base :=
      dropScratch_congr L.nvars (by rw [hsa.1]; omega) (by rw [hs.1]; omega)
        (fun i hi => hvA i (by omega)) hmA hcA amb L.base
    rw [hdropA] at heV
    have hva : sv.vars.getD base 0 = sa.vars.getD base 0 := hvV base (by omega)
    have hokS : (sv.ok && (selLoad sv.mem L'.base (sv.vars.getD base 0)).2) = true := by
      simpa [sv, mexec, FExp.eval] using hok
    simp only [Bool.and_eq_true] at hokS
    have hf : (selLoad s.mem L.base (sa.vars.getD base 0)).2 = true := by
      have := hokS.2; rwa [hmV, hmA, hbase, hva] at this
    refine ⟨?_, by rw [hcV, hcA]; exact Nat.le_refl _, fun j hj1 hj2 => (hvV j (by omega)).trans (hvA j hj2)⟩
    simp only [SStmt.toCrep, evaluate_store, heA, heV]
    have hms := memFrom_selStore L.base s.mem (sa.vars.getD base 0) (sv.vars.getD (base + 1) 0) hf
    have hsv_mem : sv.mem = s.mem := hmV.trans hmA
    have hst := dropScratch_congr L.nvars
      (s1 := { s with mem := selStore true s.mem L.base (sa.vars.getD base 0) (sv.vars.getD (base + 1) 0) })
      (s2 := mexec L' (.store (.var base) (.var (base + 1))) true sv)
      (by rw [hs.1]; omega) (by simp only [mexec]; rw [hsv.1]; omega)
      (fun k hk => by simp only [mexec]; exact ((hvV k (by omega)).trans (hvA k (by omega))).symm)
      (by simp only [mexec, FExp.eval, hva, hsv_mem, hbase]) (hcV.trans hcA).symm amb L.base
    have hleft : ({ (dropScratch L.nvars s).toCrep amb L.base with
        memory := memFrom L.base (selStore true s.mem L.base (sa.vars.getD base 0) (sv.vars.getD (base + 1) 0)) } : CrepState) =
        (dropScratch L.nvars { s with mem := selStore true s.mem L.base (sa.vars.getD base 0) (sv.vars.getD (base + 1) 0) }).toCrep amb L.base := by
      simp only [MSt.toCrep, dropScratch, selStore_length]
    dsimp only [sa, sv] at hms hst hleft
    rw [show memStoreWord ((dropScratch L.nvars s).toCrep amb L.base).memaddrs
        ((dropScratch L.nvars s).toCrep amb L.base).memory ((mexec L' (lowerExp be base a) true s).vars.getD base 0)
        (.Word ((mexec L' (lowerExp be (base + 1) v) true (mexec L' (lowerExp be base a) true s)).vars.getD (base + 1) 0)) =
        some (memFrom L.base (selStore true s.mem L.base ((mexec L' (lowerExp be base a) true s).vars.getD base 0)
          ((mexec L' (lowerExp be (base + 1) v) true (mexec L' (lowerExp be base a) true s)).vars.getD (base + 1) 0))) from hms]
    exact congrArg (fun st => Except.ok (none, st)) (hleft.trans hst)
  | storeByte a v =>
    intro base s hwf hld hbase' hs hok
    simp only [SStmt.scratch] at hbase'
    have h3 : 3 ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_max_left _ _
    have h12 : max a.scratch (1 + v.scratch) ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_max_right _ _
    have h1 : a.scratch ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_trans (Nat.le_max_left _ _) h12
    have h2 : 1 + v.scratch ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_trans (Nat.le_max_right _ _) h12
    simp only [lowerStmt, mexec] at hok ⊢
    have hok2 := mexec_ok_mono' L' (.store (.op .And (.var base) (.const alignMask))
      (patchByteE be base (base + 1) (base + 2))) true _ hok
    have hokV := mexec_ok_mono' L' (.assign (base + 2) (.load (.op .And (.var base) (.const alignMask)))) true _ hok2
    have hokA := mexec_ok_mono' L' (lowerExp be (base + 1) v) true _ hokV
    obtain ⟨hmA, hcA, hvA, heA⟩ := lowerExp_sound L L' amb be hbe hbase hnv a base s hwf.1 hld (by omega) hs hokA
    let sa := mexec L' (lowerExp be base a) true s
    have hsa : sa.Shaped L' := mexec_shaped L' _ true s hs
    obtain ⟨hmV, hcV, hvV, heV⟩ := lowerExp_sound L L' amb be hbe hbase hnv v (base + 1) sa hwf.2 (by omega) (by omega) hsa hokV
    let sv := mexec L' (lowerExp be (base + 1) v) true sa
    have hsv : sv.Shaped L' := mexec_shaped L' _ true sa hsa
    have hdropA : (dropScratch L.nvars sa).toCrep amb L.base =
        (dropScratch L.nvars s).toCrep amb L.base :=
      dropScratch_congr L.nvars (by rw [hsa.1]; omega) (by rw [hs.1]; omega)
        (fun i hi => hvA i (by omega)) hmA hcA amb L.base
    rw [hdropA] at heV
    have hva : sv.vars.getD base 0 = sa.vars.getD base 0 := hvV base (by omega)
    have hokL : (sv.ok && (selLoad sv.mem L'.base (sv.vars.getD base 0 &&& alignMask)).2) = true := by
      simpa [sv, mexec, FExp.eval, binopW] using hok2
    simp only [Bool.and_eq_true] at hokL
    have hf : (selLoad s.mem L.base (sa.vars.getD base 0 &&& alignMask)).2 = true := by
      have := hokL.2; rwa [hmV, hmA, hbase, hva] at this
    let sw := mexec L' (.assign (base + 2) (.load (.op .And (.var base) (.const alignMask)))) true sv
    have hsw : sw.Shaped L' := mexec_shaped L' _ true sv hsv
    have hsw_a : sw.vars.getD base 0 = sa.vars.getD base 0 := by
      simp only [sw, mexec, ↓reduceIte]; rw [getD_set_ne' _ (base + 2) base _ (by omega), hva]
    have hsw_v : sw.vars.getD (base + 1) 0 = sv.vars.getD (base + 1) 0 := by
      simp only [sw, mexec, ↓reduceIte]; exact getD_set_ne' _ (base + 2) (base + 1) _ (by omega)
    have hsw_w : sw.vars.getD (base + 2) 0 = (selLoad s.mem L.base (sa.vars.getD base 0 &&& alignMask)).1 := by
      simp only [sw, mexec, ↓reduceIte, FExp.eval, binopW]
      rw [getD_set_self' _ (base + 2) _ (by rw [hsv.1]; omega), hmV, hmA, hbase, hva]
    refine ⟨?_, by rw [hcV, hcA]; exact Nat.le_refl _, fun j hj1 hj2 => ?_⟩
    · rw [SStmt.toCrep, Crep.evaluate]
      simp only [heA, heV]
      have hbe' : ((dropScratch L.nvars s).toCrep amb L.base).be = be := hbe
      rw [hbe', memStoreByte_eq_patch]
      have hml : memLoadWord ((dropScratch L.nvars s).toCrep amb L.base).memaddrs
          ((dropScratch L.nvars s).toCrep amb L.base).memory (sa.vars.getD base 0 &&& alignMask) =
          some (.Word (selLoad s.mem L.base (sa.vars.getD base 0 &&& alignMask)).1) := by
        have hct : (addrsFrom L.base s.mem.length).contains (sa.vars.getD base 0 &&& alignMask) = true := by
          rw [contains_addrsFrom]; exact hf
        simp only [memLoadWord, MSt.toCrep, dropScratch, hct, ↓reduceIte, lookup_memFrom, hf]
      rw [hml]
      let mNew := selStore true s.mem L.base (sa.vars.getD base 0 &&& alignMask)
        (patchByteWord be (sa.vars.getD base 0) (sv.vars.getD (base + 1) 0)
          (selLoad s.mem L.base (sa.vars.getD base 0 &&& alignMask)).1)
      have hms := memFrom_selStore L.base s.mem (sa.vars.getD base 0 &&& alignMask)
        (patchByteWord be (sa.vars.getD base 0) (sv.vars.getD (base + 1) 0)
          (selLoad s.mem L.base (sa.vars.getD base 0 &&& alignMask)).1) hf
      have hsw_mem : sw.mem = s.mem := hmV.trans hmA
      have hst := dropScratch_congr L.nvars (s1 := { s with mem := mNew })
        (s2 := mexec L' (.store (.op .And (.var base) (.const alignMask))
          (patchByteE be base (base + 1) (base + 2))) true sw)
        (by rw [hs.1]; omega) (by simp only [mexec]; rw [hsw.1]; omega)
        (fun k hk => by
          have hv1 : sw.vars.getD k 0 = sv.vars.getD k 0 := by
            simp only [sw, mexec, ↓reduceIte]; exact getD_set_ne' _ (base + 2) k _ (by omega)
          simp only [mexec]
          exact (hv1.trans ((hvV k (by omega)).trans (hvA k (by omega)))).symm)
        (by simp only [mNew, mexec, FExp.eval, binopW, patchByteE_eval, hsw_a, hsw_v, hsw_w,
              hsw_mem, hbase])
        (by simp only [mexec, sw]; exact (hcV.trans hcA).symm) amb L.base
      have hleft : ({ (dropScratch L.nvars s).toCrep amb L.base with memory := memFrom L.base mNew } : CrepState) =
          (dropScratch L.nvars { s with mem := mNew }).toCrep amb L.base := by
        simp only [MSt.toCrep, dropScratch, mNew, selStore_length]
      have hms' : memStoreWord ((dropScratch L.nvars s).toCrep amb L.base).memaddrs
          ((dropScratch L.nvars s).toCrep amb L.base).memory (sa.vars.getD base 0 &&& alignMask)
          (.Word (patchByteWord be (sa.vars.getD base 0) (sv.vars.getD (base + 1) 0)
            (selLoad s.mem L.base (sa.vars.getD base 0 &&& alignMask)).1)) =
          some (memFrom L.base mNew) := hms
      dsimp only [sa, sv, sw, mNew] at hms' hst hleft ⊢
      rw [hbe'] at hleft
      rw [hms']
      simp only [mexec, ↓reduceIte] at hst ⊢
      exact congrArg (fun st => Except.ok (none, st)) (hleft.trans hst)
    · simp only [mexec, ↓reduceIte]
      rw [getD_set_ne' _ (base + 2) j _ (by omega), hvV j (by omega), hvA j hj2]
  | store32 a v =>
    intro base s hwf hld hbase' hs hok
    simp only [SStmt.scratch] at hbase'
    have h3 : 3 ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_max_left _ _
    have h12 : max a.scratch (1 + v.scratch) ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_max_right _ _
    have h1 : a.scratch ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_trans (Nat.le_max_left _ _) h12
    have h2 : 1 + v.scratch ≤ max 3 (max a.scratch (1 + v.scratch)) := Nat.le_trans (Nat.le_max_right _ _) h12
    simp only [lowerStmt, mexec] at hok ⊢
    have hok3 := mexec_ok_mono' L' (.store (.op .And (.var base) (.const alignMask))
      (patch32E be base (base + 1) (base + 2))) true _ hok
    have hok2 := mexec_ok_mono' L' (.assign (base + 2) (.load (.op .And (.var base) (.const alignMask)))) true _ hok3
    have hokV := mexec_ok_mono' L' (checkAlign4 base) true _ hok2
    have hokA := mexec_ok_mono' L' (lowerExp be (base + 1) v) true _ hokV
    obtain ⟨hmA, hcA, hvA, heA⟩ := lowerExp_sound L L' amb be hbe hbase hnv a base s hwf.1 hld (by omega) hs hokA
    let sa := mexec L' (lowerExp be base a) true s
    have hsa : sa.Shaped L' := mexec_shaped L' _ true s hs
    obtain ⟨hmV, hcV, hvV, heV⟩ := lowerExp_sound L L' amb be hbe hbase hnv v (base + 1) sa hwf.2 (by omega) (by omega) hsa hokV
    let sv := mexec L' (lowerExp be (base + 1) v) true sa
    have hsv : sv.Shaped L' := mexec_shaped L' _ true sa hsa
    have hdropA : (dropScratch L.nvars sa).toCrep amb L.base =
        (dropScratch L.nvars s).toCrep amb L.base :=
      dropScratch_congr L.nvars (by rw [hsa.1]; omega) (by rw [hs.1]; omega)
        (fun i hi => hvA i (by omega)) hmA hcA amb L.base
    rw [hdropA] at heV
    have hva : sv.vars.getD base 0 = sa.vars.getD base 0 := hvV base (by omega)
    have hcal : mexec L' (checkAlign4 base) true sv =
        { sv with ok := sv.ok && ((sv.vars.getD base 0).toNat % 4 == 0) } := checkAlign4_run L' base sv
    rw [hcal] at hok2 hok3 hok ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hok2
    have h4 : (sa.vars.getD base 0).toNat % 4 = 0 := hva ▸ hok2.2
    have hokL : (sv.ok && ((sv.vars.getD base 0).toNat % 4 == 0) &&
        (selLoad sv.mem L'.base (sv.vars.getD base 0 &&& alignMask)).2) = true := by
      simpa [sv, mexec, FExp.eval, binopW] using hok3
    simp only [Bool.and_eq_true] at hokL
    have hf : (selLoad s.mem L.base (sa.vars.getD base 0 &&& alignMask)).2 = true := by
      have := hokL.2; rwa [hmV, hmA, hbase, hva] at this
    let sv' : MSt := { sv with ok := sv.ok && ((sv.vars.getD base 0).toNat % 4 == 0) }
    let sw := mexec L' (.assign (base + 2) (.load (.op .And (.var base) (.const alignMask)))) true sv'
    have hsw : sw.Shaped L' := mexec_shaped L' _ true sv' hsv
    have hsw_a : sw.vars.getD base 0 = sa.vars.getD base 0 := by
      simp only [sw, sv', mexec, ↓reduceIte]; rw [getD_set_ne' _ (base + 2) base _ (by omega), hva]
    have hsw_v : sw.vars.getD (base + 1) 0 = sv.vars.getD (base + 1) 0 := by
      simp only [sw, sv', mexec, ↓reduceIte]; exact getD_set_ne' _ (base + 2) (base + 1) _ (by omega)
    have hsw_w : sw.vars.getD (base + 2) 0 = (selLoad s.mem L.base (sa.vars.getD base 0 &&& alignMask)).1 := by
      simp only [sw, sv', mexec, ↓reduceIte, FExp.eval, binopW]
      rw [getD_set_self' _ (base + 2) _ (by rw [hsv.1]; omega), hmV, hmA, hbase, hva]
    refine ⟨?_, by rw [hcV, hcA]; exact Nat.le_refl _, fun j hj1 hj2 => ?_⟩
    · rw [SStmt.toCrep, Crep.evaluate]
      simp only [heA, heV]
      have hbe' : ((dropScratch L.nvars s).toCrep amb L.base).be = be := hbe
      rw [hbe', memStore32_eq_patch]
      dsimp only [sa] at h4
      simp only [h4, beq_self_eq_true, ↓reduceIte]
      have hml : memLoadWord ((dropScratch L.nvars s).toCrep amb L.base).memaddrs
          ((dropScratch L.nvars s).toCrep amb L.base).memory (sa.vars.getD base 0 &&& alignMask) =
          some (.Word (selLoad s.mem L.base (sa.vars.getD base 0 &&& alignMask)).1) := by
        have hct : (addrsFrom L.base s.mem.length).contains (sa.vars.getD base 0 &&& alignMask) = true := by
          rw [contains_addrsFrom]; exact hf
        simp only [memLoadWord, MSt.toCrep, dropScratch, hct, ↓reduceIte, lookup_memFrom, hf]
      rw [hml]
      let mNew := selStore true s.mem L.base (sa.vars.getD base 0 &&& alignMask)
        (patch32Word be (sa.vars.getD base 0) (sv.vars.getD (base + 1) 0)
          (selLoad s.mem L.base (sa.vars.getD base 0 &&& alignMask)).1)
      have hms := memFrom_selStore L.base s.mem (sa.vars.getD base 0 &&& alignMask)
        (patch32Word be (sa.vars.getD base 0) (sv.vars.getD (base + 1) 0)
          (selLoad s.mem L.base (sa.vars.getD base 0 &&& alignMask)).1) hf
      have hsw_mem : sw.mem = s.mem := hmV.trans hmA
      have hst := dropScratch_congr L.nvars (s1 := { s with mem := mNew })
        (s2 := mexec L' (.store (.op .And (.var base) (.const alignMask))
          (patch32E be base (base + 1) (base + 2))) true sw)
        (by rw [hs.1]; omega) (by simp only [mexec]; rw [hsw.1]; omega)
        (fun k hk => by
          have hv1 : sw.vars.getD k 0 = sv.vars.getD k 0 := by
            simp only [sw, sv', mexec, ↓reduceIte]; exact getD_set_ne' _ (base + 2) k _ (by omega)
          simp only [mexec]
          exact (hv1.trans ((hvV k (by omega)).trans (hvA k (by omega)))).symm)
        (by simp only [mNew, mexec, FExp.eval, binopW, patch32E_eval, hsw_a, hsw_v, hsw_w,
              hsw_mem, hbase])
        (by simp only [mexec, sw, sv']; exact (hcV.trans hcA).symm) amb L.base
      have hleft : ({ (dropScratch L.nvars s).toCrep amb L.base with memory := memFrom L.base mNew } : CrepState) =
          (dropScratch L.nvars { s with mem := mNew }).toCrep amb L.base := by
        simp only [MSt.toCrep, dropScratch, mNew, selStore_length]
      have hms' : memStoreWord ((dropScratch L.nvars s).toCrep amb L.base).memaddrs
          ((dropScratch L.nvars s).toCrep amb L.base).memory (sa.vars.getD base 0 &&& alignMask)
          (.Word (patch32Word be (sa.vars.getD base 0) (sv.vars.getD (base + 1) 0)
            (selLoad s.mem L.base (sa.vars.getD base 0 &&& alignMask)).1)) =
          some (memFrom L.base mNew) := hms
      dsimp only [sa, sv, sv', sw, mNew] at hms' hst hleft ⊢
      rw [hbe'] at hleft
      rw [hms']
      simp only [mexec, ↓reduceIte] at hst ⊢
      exact congrArg (fun st => Except.ok (none, st)) (hleft.trans hst)
    · simp only [mexec, ↓reduceIte]
      rw [getD_set_ne' _ (base + 2) j _ (by omega), hvV j (by omega), hvA j hj2]
  | seq a b iha ihb =>
    intro base s hwf hld hbase' hs hok
    simp only [SStmt.scratch] at hbase'
    have h1 : a.scratch ≤ max a.scratch b.scratch := Nat.le_max_left _ _
    have h2 : b.scratch ≤ max a.scratch b.scratch := Nat.le_max_right _ _
    rw [lowerStmt, mexec] at hok ⊢
    have hokA := mexec_ok_mono' L' (lowerStmt be base b) true _ hok
    obtain ⟨ea, ca, hva⟩ := iha base s hwf.1 hld (by omega) hs hokA
    obtain ⟨eb, cb, hvb⟩ := ihb base (mexec L' (lowerStmt be base a) true s) hwf.2 hld (by omega)
      (mexec_shaped L' _ true s hs) hok
    have hle : ((dropScratch L.nvars (mexec L' (lowerStmt be base a) true s)).toCrep amb L.base).clock ≤
        ((dropScratch L.nvars s).toCrep amb L.base).clock := ca
    rw [SStmt.toCrep, evaluate_seq, ea]
    simp only [fixClock_of_le hle]
    exact ⟨eb, Nat.le_trans cb ca, fun j hj1 hj2 => (hvb j hj1 hj2).trans (hva j hj1 hj2)⟩
  | ite c t e iht ihe =>
    intro base s hwf hld hbase' hs hok
    simp only [SStmt.scratch] at hbase'
    have h1 : c.scratch ≤ max c.scratch (max t.scratch e.scratch) := Nat.le_max_left _ _
    have h23 : max t.scratch e.scratch ≤ max c.scratch (max t.scratch e.scratch) := Nat.le_max_right _ _
    have h2 : t.scratch ≤ max c.scratch (max t.scratch e.scratch) := Nat.le_trans (Nat.le_max_left _ _) h23
    have h3 : e.scratch ≤ max c.scratch (max t.scratch e.scratch) := Nat.le_trans (Nat.le_max_right _ _) h23
    rw [lowerStmt, mexec] at hok ⊢
    have hokC := mexec_ok_mono' L' (.ite (.var base) (lowerStmt be base t) (lowerStmt be base e)) true _ hok
    obtain ⟨hmC, hcC, hvC, heC⟩ := lowerExp_sound L L' amb be hbe hbase hnv c base s hwf.1 hld (by omega) hs hokC
    let sc := mexec L' (lowerExp be base c) true s
    have hsc : sc.Shaped L' := mexec_shaped L' _ true s hs
    have hdropC : (dropScratch L.nvars sc).toCrep amb L.base =
        (dropScratch L.nvars s).toCrep amb L.base :=
      dropScratch_congr L.nvars (by rw [hsc.1]; omega) (by rw [hs.1]; omega)
        (fun i hi => hvC i (by omega)) hmC hcC amb L.base
    rw [SStmt.toCrep, evaluate_if, heC]
    by_cases hz : sc.vars.getD base 0 = 0
    · have hz' : ((FExp.var base).eval L' sc).1 = 0 := by simpa [FExp.eval] using hz
      rw [mexec_ite_zero L' (.var base) _ _ sc hz'] at hok ⊢
      have hsc_ok : ({ sc with ok := sc.ok && ((FExp.var base).eval L' sc).2 } : MSt) = sc := by
        simp [FExp.eval]
      rw [hsc_ok] at hok ⊢
      obtain ⟨ee, ce, hve⟩ := ihe base sc hwf.2.2 hld (by omega) hsc hok
      rw [hdropC] at ee
      dsimp only [sc] at hz
      simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ee, by rw [← hcC]; exact ce,
        fun j hj1 hj2 => (hve j hj1 hj2).trans (hvC j hj2)⟩
    · have hz' : ((FExp.var base).eval L' sc).1 ≠ 0 := by simpa [FExp.eval] using hz
      rw [mexec_ite_nonzero L' (.var base) _ _ sc hz'] at hok ⊢
      have hsc_ok : ({ sc with ok := sc.ok && ((FExp.var base).eval L' sc).2 } : MSt) = sc := by
        simp [FExp.eval]
      rw [hsc_ok] at hok ⊢
      obtain ⟨et, ct, hvt⟩ := iht base sc hwf.2.1 hld (by omega) hsc hok
      rw [hdropC] at et
      have hnz : (sc.vars.getD base 0 != 0) = true := by simpa using hz
      dsimp only [sc] at hnz
      simp only [hnz, ↓reduceIte]
      exact ⟨et, by rw [← hcC]; exact ct,
        fun j hj1 hj2 => (hvt j hj1 hj2).trans (hvC j hj2)⟩
  | «while» n c b ihb =>
    intro base s hwf hld hbase' hs hok
    simp only [SStmt.scratch] at hbase'
    have h1 : c.scratch ≤ max c.scratch (1 + b.scratch) := Nat.le_max_left _ _
    have h2 : 1 + b.scratch ≤ max c.scratch (1 + b.scratch) := Nat.le_max_right _ _
    rw [lowerStmt, mexec] at hok ⊢
    have hokC := mexec_ok_mono' L' (.while n (.var base)
      (.seq (lowerStmt be (base + 1) b) (lowerExp be base c))) true _ hok
    obtain ⟨hmC, hcC, hvC, heC⟩ := lowerExp_sound L L' amb be hbe hbase hnv c base s hwf.1 hld (by omega) hs hokC
    let sc := mexec L' (lowerExp be base c) true s
    have hsc : sc.Shaped L' := mexec_shaped L' _ true s hs
    have hdropC : (dropScratch L.nvars sc).toCrep amb L.base =
        (dropScratch L.nvars s).toCrep amb L.base :=
      dropScratch_congr L.nvars (by rw [hsc.1]; omega) (by rw [hs.1]; omega)
        (fun i hi => hvC i (by omega)) hmC hcC amb L.base
    have heC' : Crep.eval ((dropScratch L.nvars sc).toCrep amb L.base) c.toCrep =
        some (.Word (sc.vars.getD base 0)) := by rw [hdropC]; exact heC
    rw [mexec] at hok ⊢
    obtain ⟨ew, cw⟩ := mloop_subword_sound L L' amb be hbe hbase hnv c b base hwf.1 hld (by omega)
      (fun st hst hokst => ihb (base + 1) st hwf.2 (by omega) (by omega) hst hokst)
      n sc hsc heC' hok
    rw [hdropC] at ew
    refine ⟨ew, by rw [← hcC]; exact cw, fun j hj1 hj2 => ?_⟩
    -- Prove loop preserves all slots `< base`
    have hloop_pres : ∀ (k : Nat) (en : Bool) (st : MSt), st.Shaped L' →
        (mloop L' (.var base) (mexec L' (.seq (lowerStmt be (base + 1) b) (lowerExp be base c))) k en st).ok = true →
        (mloop L' (.var base) (mexec L' (.seq (lowerStmt be (base + 1) b) (lowerExp be base c))) k en st).vars.getD j 0 =
          st.vars.getD j 0 := by
      intro k
      induction k with
      | zero => intro _ _ _ _; rfl
      | succ k ihk =>
        intro en st hst hokk
        by_cases hlive : (en && ((FExp.var base).eval L' st).1 != 0) = true
        · have he1 : en = true := (Bool.and_eq_true _ _ |>.mp hlive).1
          have hnz : ((FExp.var base).eval L' st).1 ≠ 0 := by
            have := (Bool.and_eq_true _ _ |>.mp hlive).2; simpa using this
          subst he1
          rw [mloop_succ_live L' (.var base) _ k st hnz] at hokk ⊢
          let st1 : MSt := { st with ok := st.ok && true && (st.clock != 0), clock := st.clock - 1 }
          have hokB' : (mexec L' (.seq (lowerStmt be (base + 1) b) (lowerExp be base c)) true st1).ok = true :=
            mexec_ok_mono' L' (.while k (.var base) (.seq (lowerStmt be (base + 1) b) (lowerExp be base c))) true _ hokk
          have hokb1 := mexec_ok_mono' L' (lowerExp be base c) true _ hokB'
          obtain ⟨_, _, hvb1⟩ := ihb (base + 1) st1 hwf.2 (by omega) (by omega) hst hokb1
          obtain ⟨_, _, hvc1, _⟩ := lowerExp_sound L L' amb be hbe hbase hnv c base _ hwf.1 hld (by omega)
            (mexec_shaped L' _ true st1 hst) hokB'
          have hstep1 : (mexec L' (.seq (lowerStmt be (base + 1) b) (lowerExp be base c)) true st1).vars.getD j 0 =
              st.vars.getD j 0 :=
            (hvc1 j hj2).trans (hvb1 j hj1 (by omega))
          exact (ihk true _ (mexec_shaped L' _ true st1 hst) hokk).trans hstep1
        · cases en
          · rw [mloop_disabled L' _ _ (mexec_disabled L' _) (k + 1) st]
          · have hz' : ((FExp.var base).eval L' st).1 = 0 :=
              Classical.byContradiction fun hne => hlive (by
                have hb : (((FExp.var base).eval L' st).1 != 0) = true := bne_iff_ne.mpr hne
                rw [Bool.true_and]; exact hb)
            rw [mloop_succ_exit L' (.var base) _ (mexec_disabled L' _) k st hz']
    exact (hloop_pres n true sc hsc hok).trans (hvC j hj2)

/-! ## End-to-end PIOP descriptor & Twist-RAM soundness for subword programs -/

/-- **PIOP descriptor soundness for subword programs (`LoadByte`, `StoreByte`, `Load32`, `Store32`).** -/
theorem subword_sound (L : Layout) (amb : CrepState) (p : SStmt) (sIn sOut : MSt)
    (hwf : p.WF L) (hb : p.BoundsWord)
    (hin : sIn.Shaped L) (hout : sOut.Shaped (extLayout L p))
    (hcost : compileCost (extLayout L p) (lowerStmt amb.be L.nvars p) ≤ 2 ^ 24)
    (wit : TableAssignment)
    (hsat : Sat (compileDescriptor (extLayout L p) (lowerStmt amb.be L.nvars p))
      (statementOf (extLayout L p) (lowerStmt amb.be L.nvars p) (extState sIn p.scratch) sOut) wit) :
    Crep.evaluate p.toCrep (sIn.toCrep amb L.base) =
      .ok (none, (dropScratch L.nvars sOut).toCrep amb L.base) := by
  let L' := extLayout L p
  let f := lowerStmt amb.be L.nvars p
  have hfwf : f.WF L' := lowerStmt_wf L L' amb.be p L.nvars (by simp [L', extLayout])
    (by simp [L', extLayout]) hwf
  have hfb : f.BoundsWord := lowerStmt_boundsWord amb.be L.nvars p hb
  have hsin' : (extState sIn p.scratch).Shaped L' :=
    ⟨by simp [extState, L', extLayout, hin.1], hin.2⟩
  have hreg := compileRegion_sound (fragRegion L' f) (fragRegion_isWord L' f hfwf hfb) hcost
    (encode L' (accepted (extState sIn p.scratch))) (encode_lt L' (accepted (extState sIn p.scratch)))
    (encode L' (accepted sOut)) (encode_lt L' (accepted sOut)) wit hsat
  rw [fragRegion_eval L' f (accepted (extState sIn p.scratch)) hsin' hfwf hfb] at hreg
  have ⟨hvEq, hmEq, hcEq, hoEq⟩ :=
    encode_inj (⟨hout.1, hout.2⟩ : (accepted sOut).Shaped L')
      (mexec_shaped L' f true (accepted (extState sIn p.scratch)) hsin') hreg
  have heq : accepted sOut = mexec L' f true (accepted (extState sIn p.scratch)) := by
    cases h1 : accepted sOut; cases h2 : mexec L' f true (accepted (extState sIn p.scratch))
    simp only [h1, h2] at hvEq hmEq hcEq hoEq
    simp [hvEq, hmEq, hcEq, hoEq]
  have hok : (mexec L' f true (accepted (extState sIn p.scratch))).ok = true := by
    rw [← heq]; rfl
  obtain ⟨hev, _, _⟩ := lowerStmt_sound L L' amb amb.be rfl rfl (by simp [L', extLayout]) p L.nvars
    (accepted (extState sIn p.scratch)) hwf (Nat.le_refl _) (by simp [L', extLayout]) hsin' hok
  have hdropIn : (dropScratch L.nvars (accepted (extState sIn p.scratch))).toCrep amb L.base =
      sIn.toCrep amb L.base := by
    have ht : (sIn.vars ++ List.replicate p.scratch 0#64).take L.nvars = sIn.vars := by
      rw [List.take_append_of_le_length (by rw [hin.1]; exact Nat.le_refl _),
        List.take_of_length_le (by rw [hin.1]; exact Nat.le_refl _)]
    simp [dropScratch, accepted, extState, MSt.toCrep, ht]
  rw [hdropIn, ← heq] at hev
  simpa [dropScratch, accepted, MSt.toCrep] using hev

/-- Soundness for the original crepLang program recognized with the input clock. -/
theorem recognized_subword_sound (L : Layout) (amb : CrepState) (prog : Crep.Prog)
    (p : SStmt) (sIn sOut : MSt) (found : SStmt.ofCrep sIn.clock.toNat prog = some p)
    (hwf : p.WF L) (hin : sIn.Shaped L) (hout : sOut.Shaped (extLayout L p))
    (hcost : compileCost (extLayout L p) (lowerStmt amb.be L.nvars p) ≤ 2 ^ 24)
    (wit : TableAssignment)
    (hsat : Sat (compileDescriptor (extLayout L p) (lowerStmt amb.be L.nvars p))
      (statementOf (extLayout L p) (lowerStmt amb.be L.nvars p) (extState sIn p.scratch) sOut) wit) :
    Crep.evaluate prog (sIn.toCrep amb L.base) =
      .ok (none, (dropScratch L.nvars sOut).toCrep amb L.base) := by
  rw [← SStmt.toCrep_ofCrep _ _ _ found]
  exact subword_sound L amb p sIn sOut hwf (SStmt.boundsWord_ofCrep sIn.clock _ _ found) hin hout hcost wit hsat

/-- **Twist-RAM (`O(1)` per access) soundness for subword programs.**
Subword programs lowered by `lowerStmt` compile directly through `TwistRam.twistRegion` with zero
`O(ncells)` memory-mux overhead. -/
theorem subword_twist_sound (L : Layout) (amb : CrepState) (p : SStmt)
    (sIn : MSt) (sOut : TwistRam.TSt) (resps : Nat → Word)
    (tr : Nat → Dsig.Piop.Twist.Cycle Word) (inc : Nat → Word)
    (hwf : p.WF L)
    (hin : sIn.Shaped L) (houtV : sOut.vars.length = (extLayout L p).nvars)
    (hmemLt : L.ncells < 2 ^ 61)
    (hcost : regionCost (TwistRam.twistRegion (extLayout L p).nvars (lowerStmt amb.be L.nvars p)) ≤ 2 ^ 24)
    (outW : Fin (TwistRam.nPortsT (extLayout L p).nvars (lowerStmt amb.be L.nvars p).ramEvents) → Nat)
    (houtLt : ∀ j, outW j < W64)
    (wit : TableAssignment)
    (hsat : Sat (compileRegion (TwistRam.twistRegion (extLayout L p).nvars (lowerStmt amb.be L.nvars p)))
      (regionStatement (TwistRam.twistRegion (extLayout L p).nvars (lowerStmt amb.be L.nvars p))
        (TwistRam.encodeTwistIn (extLayout L p).nvars (lowerStmt amb.be L.nvars p).ramEvents
          ⟨(extState sIn p.scratch).vars, sIn.clock, true⟩ resps) outW) wit)
    (hOutVars : ∀ i (hi : i < (extLayout L p).nvars),
      outW ⟨i, by unfold TwistRam.nPortsT; omega⟩ = (sOut.vars.getD i 0).toNat)
    (hOutClk : outW ⟨(extLayout L p).nvars, by unfold TwistRam.nPortsT; omega⟩ = sOut.clock.toNat)
    (hOutOk : outW ⟨(extLayout L p).nvars + 1, by unfold TwistRam.nPortsT; omega⟩ = 1)
    (hTwist : TwistRam.TwistRealizes L.base sIn.mem
      (TwistRam.decodeEvents (extLayout L p).nvars (lowerStmt amb.be L.nvars p).ramEvents outW) tr inc) :
    ∃ memFinal : List Word,
      memFinal.length = L.ncells ∧
      TwistRam.MemMatches memFinal
        (Dsig.Piop.Twist.memAt (fun k => sIn.mem.getD k 0) tr (lowerStmt amb.be L.nvars p).ramEvents) ∧
      Crep.evaluate p.toCrep (sIn.toCrep amb L.base) =
        .ok (none, (dropScratch L.nvars (TwistRam.withMem { sOut with ok := true } memFinal)).toCrep amb L.base) := by
  let L' := extLayout L p
  let f := lowerStmt amb.be L.nvars p
  let tsIn : TwistRam.TSt := ⟨(extState sIn p.scratch).vars, sIn.clock, true⟩
  have hfwf : f.WF L' := lowerStmt_wf L L' amb.be p L.nvars (by simp [L', extLayout])
    (by simp [L', extLayout]) hwf
  have hinV : tsIn.vars.length = L'.nvars := by simp [tsIn, extState, L', extLayout, hin.1]
  have hwf0 := (TwistRam.wf_ignore_mem L' f).mp hfwf
  have hreg := compileRegion_sound (TwistRam.twistRegion L'.nvars f)
    (TwistRam.twistRegion_isWord L'.nvars f hwf0) hcost
    _ (TwistRam.encodeTwistIn_lt _ _ _ _) outW houtLt wit hsat
  rw [TwistRam.twistRegion_eval L'.nvars f tsIn resps hinV hwf0] at hreg
  have hevsEq : TwistRam.decodeEvents L'.nvars f.ramEvents outW =
      (TwistRam.texec resps f true 0 tsIn).2 := by
    rw [hreg]
    exact TwistRam.decodeEvents_encodeTwistOut L'.nvars f.ramEvents _ _
      (TwistRam.texec_length resps f true 0 _)
  rw [hevsEq] at hTwist
  have ⟨hcheckOk, hmemFinal⟩ := TwistRam.checkRam_of_twistRealizes (by rw [hin.2]; exact hmemLt) hTwist
  have hmexec := TwistRam.texec_sound_mexec L' resps f true 0 tsIn sIn.mem hcheckOk
  have hokOut : (TwistRam.texec resps f true 0 tsIn).1.ok = true := by
    have hltOk : L'.nvars + 1 < TwistRam.nPortsT L'.nvars f.ramEvents := by
      unfold TwistRam.nPortsT; omega
    have h := congrFun hreg ⟨L'.nvars + 1, hltOk⟩
    have hOutOk' : outW ⟨L'.nvars + 1, hltOk⟩ = 1 := hOutOk
    rw [hOutOk'] at h
    simp only [TwistRam.encodeTwistOut, show ¬(L'.nvars + 1 < L'.nvars) by omega,
      show ¬(L'.nvars + 1 = L'.nvars) by omega, ↓reduceIte] at h
    cases hk : (TwistRam.texec resps f true 0 tsIn).1.ok <;> simp [hk, Pancake.boolWord] at h ⊢
  have hvarsEq : (TwistRam.texec resps f true 0 tsIn).1.vars = sOut.vars := by
    have hlen1 : (TwistRam.texec resps f true 0 tsIn).1.vars.length = L'.nvars := by
      rw [TwistRam.texec_vars_length]; exact hinV
    apply List.ext_getElem (by rw [hlen1, houtV])
    intro i h1 h2
    have hi : i < L'.nvars := by omega
    have hltI : i < TwistRam.nPortsT L'.nvars f.ramEvents := by
      unfold TwistRam.nPortsT; omega
    have h := congrFun hreg ⟨i, hltI⟩
    have hOutV' : outW ⟨i, hltI⟩ = (sOut.vars.getD i 0).toNat := hOutVars i hi
    rw [hOutV'] at h
    simp only [TwistRam.encodeTwistOut, hi, ↓reduceIte, BitVec.toNat_inj] at h
    simpa [List.getD_eq_getElem?_getD, h1, h2] using h.symm
  have hclkEq : (TwistRam.texec resps f true 0 tsIn).1.clock = sOut.clock := by
    have hltC : L'.nvars < TwistRam.nPortsT L'.nvars f.ramEvents := by
      unfold TwistRam.nPortsT; omega
    have h := congrFun hreg ⟨L'.nvars, hltC⟩
    have hOutC' : outW ⟨L'.nvars, hltC⟩ = sOut.clock.toNat := hOutClk
    rw [hOutC'] at h
    simp only [TwistRam.encodeTwistOut, show ¬(L'.nvars < L'.nvars) by omega, ↓reduceIte,
      BitVec.toNat_inj] at h
    exact h.symm
  have hsin' : (TwistRam.withMem tsIn sIn.mem).Shaped L' := ⟨hinV, hin.2⟩
  obtain ⟨hev, _, _⟩ := lowerStmt_sound L L' amb amb.be rfl rfl (by simp only [L', extLayout]; omega) p L.nvars
    (TwistRam.withMem tsIn sIn.mem) hwf (Nat.le_refl _) (by simp only [L', extLayout]; omega) hsin'
    (by rw [hmexec]; exact hokOut)
  have hdropIn : (dropScratch L.nvars (TwistRam.withMem tsIn sIn.mem)).toCrep amb L.base =
      sIn.toCrep amb L.base := by
    have ht : (sIn.vars ++ List.replicate p.scratch 0#64).take L.nvars = sIn.vars := by
      rw [List.take_append_of_le_length (by rw [hin.1]; exact Nat.le_refl _),
        List.take_of_length_le (by rw [hin.1]; exact Nat.le_refl _)]
    simp [dropScratch, TwistRam.withMem, tsIn, extState, MSt.toCrep, ht]
  rw [hdropIn, hmexec] at hev
  refine ⟨(TwistRam.checkRam L.base sIn.mem (TwistRam.texec resps f true 0 tsIn).2).1,
    by rw [TwistRam.checkRam_length]; exact hin.2, ?_, ?_⟩
  · simpa [TwistRam.texec_length] using hmemFinal
  · simpa [L', extLayout, dropScratch, TwistRam.withMem, MSt.toCrep, hvarsEq, hclkEq] using hev

/-! ## Concrete `#tooth`s for subword alignment, endianness, and sibling-byte preservation -/

/-- Tooth 1: `Load32` at a misaligned address (`base + 2`, not divisible by 4) is rejected
(`ok = false` in `lowerStmt` AND `Error` in `Crep.evaluate`), even though `byteAlign (base + 2)`
is in bounds. -/
#tooth tooth_load32_misaligned_rejected :
    let L : Layout := ⟨1, 1, 0x1000#64⟩
    let p : SStmt := .assign 0 (.load32 (.const 0x1002#64))
    let sIn : MSt := ⟨[0], [0x0123456789abcdef#64], 5, true⟩
    let L' := extLayout L p
    (mexec L' (lowerStmt false L.nvars p) true (extState sIn p.scratch)).ok = false ∧
    Crep.evaluate p.toCrep (sIn.toCrep ⟨[], [], [], [], [], 0, false, 0, 0, [], 0, []⟩ L.base) =
      .ok (some .Error, sIn.toCrep ⟨[], [], [], [], [], 0, false, 0, 0, [], 0, []⟩ L.base) := by
  refine ⟨by decide, ?_⟩
  simp [SStmt.toCrep, SExp.toCrep, evaluate_assign, Crep.eval, memLoad32, MSt.toCrep]

/-- Tooth 2: Endianness matters — `LoadByte` at `base + 0` on `0x0123456789abcdef` yields
`0xef` under little-endian (`be = false`) and `0x01` under big-endian (`be = true`). -/
#tooth tooth_subword_endianness_matters :
    let L : Layout := ⟨1, 1, 0x1000#64⟩
    let p : SStmt := .assign 0 (.loadByte (.const 0x1000#64))
    let sIn : MSt := ⟨[0], [0x0123456789abcdef#64], 5, true⟩
    let L' := extLayout L p
    (mexec L' (lowerStmt false L.nvars p) true (extState sIn p.scratch)).vars.getD 0 0 = 0xef#64 ∧
    (mexec L' (lowerStmt true L.nvars p) true (extState sIn p.scratch)).vars.getD 0 0 = 0x01#64 :=
  ⟨by decide, by decide⟩

/-- Tooth 3: `StoreByte` at unaligned `base + 3` writes only byte 3 and preserves the other 7
bytes, and `Store32` at `base + 4` writes only the high 32 bits (LE), matching `Crep.evaluate`. -/
#tooth tooth_storeByte_store32_preserves_siblings :
    let L : Layout := ⟨1, 1, 0x1000#64⟩
    let p : SStmt := .seq (.storeByte (.const 0x1003#64) (.const 0xaa#64))
      (.store32 (.const 0x1004#64) (.const 0x11223344#64))
    let sIn : MSt := ⟨[0], [0x0123456789abcdef#64], 5, true⟩
    let L' := extLayout L p
    (mexec L' (lowerStmt false L.nvars p) true (extState sIn p.scratch)).ok = true ∧
    (mexec L' (lowerStmt false L.nvars p) true (extState sIn p.scratch)).mem =
      [0x11223344aaabcdef#64] :=
  ⟨by decide, by decide⟩

end PanZk.Compile.Subword
