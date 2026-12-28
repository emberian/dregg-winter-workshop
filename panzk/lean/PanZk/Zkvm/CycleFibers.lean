-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.FibersSound
import PanZk.Zkvm.CyclePieces
import PanZk.Zkvm.CycleWork

/-!
# The folds of a child's opening, read as a cycle key's rows are

`Dsig.Sheetpan.FibersSound.opened_folds` is about any meaning of the shift
codes that satisfies `Shifts`. The shifts of a cycle key's word rows,
`CycleWork.ops`, do (`shifts`), and its table reading is `CyclePieces.reading`
(`reading_eq`). So in a table that satisfies a key's fiber rows, each stage's
fold slot is `BinPcsVerify.foldFiber` of the draw's fiber (`draw_folds`).
-/

namespace PanZk.Zkvm.CycleFibers

open Dsig.Sheetpan Dsig.Sheetpan.Fibers Dsig.Sheetpan.FibersSound
open PanZk.Zkvm.WordCompile (ShiftOp)
open PanZk.Zkvm.CycleWork (ops ops_zero)

set_option autoImplicit false

theorem reading_eq : FibersSound.reading = CyclePieces.reading := rfl

theorem unpack_sll : ∀ n, n < 64 → ShiftOp.unpack (UInt32.ofNat (sll n)) = some (.sll (UInt8.ofNat n)) := by decide
theorem unpack_srl : ∀ n, n < 64 → ShiftOp.unpack (UInt32.ofNat (srl n)) = some (.srl (UInt8.ofNat n)) := by decide

theorem byte (n : Nat) (h : n < 64) : (UInt8.ofNat n).toNat = n :=
  UInt8.toNat_ofNat_of_lt' (show n < 2 ^ 8 by omega)

/-- The shifts of a key's word rows are what the fiber rows take them for. -/
theorem shifts : Shifts ops where
  id := ops_zero
  sll n x h := by
    simp only [ops, unpack_sll n h, ShiftOp.eval, byte n h, show ¬ n ≥ 64 by omega, ite_false]
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]
    exact BitVec.toNat_shiftLeft
  srl n x h := by
    simp only [ops, unpack_srl n h, ShiftOp.eval, byte n h, show ¬ n ≥ 64 by omega, ite_false]
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]
    exact BitVec.toNat_ushiftRight ..
  sar x := by
    have hu : ShiftOp.unpack (UInt32.ofNat (sar 63)) = some (.sar 63) := by decide
    simp only [ops, hu, ShiftOp.eval, show min (63 : UInt8).toNat 63 = 63 from rfl]
    apply UInt64.toBitVec_inj.1
    have hm : x.toBitVec.msb = x.toNat.testBit 63 := BitVec.msb_eq_getLsbD_last _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight, hm]
    have h63 : x.toBitVec.getLsbD 63 = x.toNat.testBit 63 := rfl
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · rw [if_pos (by omega), Nat.add_zero, h63]
      cases x.toNat.testBit 63 <;> decide
    · rw [if_neg (by omega)]
      cases x.toNat.testBit 63
      · simp
      · have ones : ∀ i, i < 64 → (0xffffffffffffffff : UInt64).toBitVec.getLsbD i = true := by decide
        simp only [ite_true, ones i hi, Bool.and_true]
        simp; omega

/-- `opened_folds` at the shifts and the reading of a key's rows. -/
theorem draw_folds {seg : Nat → Seg} {draws sel pr out : Nat} (route coord fib : Nat) (h2 : sel < 2)
    (hPw : (points.piece [draws, sel]).WordsHold ops fun i => seg (if i = 0 then route else coord))
    (hP : (points.piece [draws, sel]).Holds CyclePieces.reading fun i => seg (if i = 0 then route else coord))
    (hF : (folds.piece [draws, 8, pr, 3, sel]).Holds CyclePieces.reading fun i => seg (if i = 0 then coord else fib))
    (hSw : (select.piece [draws, out, sel]).WordsHold ops fun i => seg (if i = 0 then route else fib))
    (hS : (select.piece [draws, out, sel]).Holds CyclePieces.reading fun i => seg (if i = 0 then route else fib))
    (q : Nat) (hq : q < draws)
    (hroute : ∀ st, st < 2 → (seg route (q * 32 + (1 + st))).toNat = index (.of sel) (seg route (q * 32)) st) :
    let s := Sched.of sel
    let idx := index s (seg route (q * 32))
    let coins := ((List.range s.steps).map (coinPair (seg fib) 8)).toArray
    (∀ st, st < 3 → slotOf (seg fib) 8 q (foldAt st) =
      Dsig.Spine.BinPcsVerify.foldFiber (Dsig.Spine.BinPcsVerify.twBases s.dom (s.steps + 1)) coins (idx st) (s.depth st)
        (s.start st) (fiber s (seg fib) 8 q st)) ∧
    (fiber s (seg fib) 8 q 1).getD (idx 0 % 2 ^ s.depth 1) 0 = slotOf (seg fib) 8 q out ∧
    (fiber s (seg fib) 8 q 2).getD (idx 1 % 2 ^ s.depth 2) 0 = slotOf (seg fib) 8 q (foldAt 1) :=
  opened_folds shifts route coord fib h2 hPw hP hF hSw hS q hq hroute

#assert_std_axioms shifts draw_folds

end PanZk.Zkvm.CycleFibers
