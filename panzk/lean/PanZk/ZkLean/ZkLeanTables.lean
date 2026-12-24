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

end PanZk.ZkLean.SemVmBookSound
