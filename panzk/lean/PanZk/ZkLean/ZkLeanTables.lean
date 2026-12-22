import PanZk.ZkLean.ZkHolRegionsCore

/-!
# `PanZk.ZkLean.ZkLeanTables`: where `zkLeanSemBook` keeps its certified tables

The root's bundle holds three arrays of certified rows: levels, expressions and cut facts. `R_4`
certifies every slot below the count the bundle states; `R_12` and `R_13` read a slot and check only
its index. These are the addresses, as functions of the heap and the bundle pointer, that the
region contracts of both sides are stated with.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false

/-- `pack32`. -/
abbrev packW (lo hi : BitVec 64) : BitVec 64 := (lo &&& 0xFFFFFFFF#64) ||| (hi <<< 32)

/-- Rows of the level, expression and cut tables. -/
abbrev nLvl (mem : Heap) (b : BitVec 64) : Nat := ((mem (b + 10#64)).2 &&& 0xFFFF#64).toNat
abbrev nExpr (mem : Heap) (b : BitVec 64) : Nat := (((mem (b + 10#64)).2 >>> 16) &&& 0xFFFF#64).toNat
abbrev nCut (mem : Heap) (b : BitVec 64) : Nat := (((mem (b + 10#64)).2 >>> 32) &&& 0xFFFF#64).toNat

/-- The record of slot `i`: for a level or an expression a data record at `p` and the row's hash
at `p + 2`; for a cut the fact record. -/
abbrev lvlPtr (mem : Heap) (b i : BitVec 64) : BitVec 64 := (mem ((mem (b + 2#64)).1 + i)).2
abbrev exprPtr (mem : Heap) (b i : BitVec 64) : BitVec 64 := (mem ((mem (b + 2#64)).2 + i)).2
abbrev cutPtr (mem : Heap) (b i : BitVec 64) : BitVec 64 := (mem ((mem (b + 3#64)).1 + i)).2

/-- The rank of a fact record. -/
abbrev factRank (r : Hash256) : BitVec 64 := r.1 >>> 32

/-- The regions that derive facts. -/
def FactRegion (r : BitVec 64) : Prop := r = 8#64 ∨ r = 9#64 ∨ r = 10#64 ∨ r = 11#64 ∨ r = 14#64

/-- A successful call of region `r` on `(a0, a1)` returned `ret`. -/
def Called (CallOk : SRec → Prop) (r a0 a1 ret : BitVec 64) : Prop :=
  ∃ f f' : BitVec 64, CallOk ⟨r, a0, a1, f, ret, f', 0#64, []⟩

/-- The argument with which `R_12` opens level handle `i`. -/
abbrev lvlArg (i : BitVec 64) : BitVec 64 := i ||| 0x100000000#64

theorem hi32_bound (x : BitVec 64) : (hi32 x).toNat < 2 ^ 32 := by
  show (x >>> 32).toNat < _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt; omega

theorem lo32_bound (x : BitVec 64) : (lo32 x).toNat < 2 ^ 32 := by
  show (x &&& 0xFFFFFFFF#64).toNat < _
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A word below `2 ^ 32` is its own low half. -/
theorem lo32_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 32) : lo32 x = x := by
  apply BitVec.eq_of_toNat_eq
  show (x &&& 0xFFFFFFFF#64).toNat = _
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem maskOf_eq_zero_iff (b : Bool) : maskOf b = 0#64 ↔ b = false := by
  cases b <;> simp [maskOf]

theorem maskOf_and_maskOf (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by
  cases a <;> cases b <;> decide

theorem mask_and_eq_zero (b : Bool) (x : BitVec 64) : maskOf b &&& x = 0#64 ↔ (b = true → x = 0#64) := by
  cases b
  · simp [maskOf]
  · have : maskOf true = BitVec.allOnes 64 := rfl
    rw [this, BitVec.allOnes_and]; simp

/-- Reads a trap on an OR of gated differences (`R_9`) as one implication per check. -/
macro "zl_batched" h:ident : tactic => `(tactic|
  simp only [Classical.not_not, or_eq_zero_iff_and, mask_and_eq_zero, BitVec.xor_eq_zero_iff, decide_eq_true_eq,
    Bool.or_eq_true, Bool.and_eq_true] at $h:ident)

/-- Reads the guard and mux wires `sop_prune_wires` leaves as propositions about heap words, and
drops what the guards already decide. -/
macro "zl_words" : tactic => `(tactic|
  simp only [muxVal64, isZeroMask64, neZeroMask64, ltuMask64, maskOf_or_maskOf, maskOf_not_eq,
    maskOf_and_maskOf, maskOf_getLsbD_zero, maskOf_eq_zero_iff,
    BitVec.xor_eq_zero_iff, decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.not_eq_false', ne_eq] at *)

/-- Rewrites with the listed facts wherever they decide a guard. -/
syntax "zl_fire" "[" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| zl_fire [$hs,*] $[$l]?) => `(tactic|
      simp only [$hs,*, BitVec.reduceEq, ↓reduceIte, not_true_eq_false, not_false_eq_true, decide_true,
        decide_false, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true,
        Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        true_and, and_true, false_and, and_false,
        true_or, or_true, false_or, or_false, forall_const, false_implies, imp_false,
        true_implies, implies_true] $[$l]?)

end PanZk.ZkLean.SemVmBookSound
