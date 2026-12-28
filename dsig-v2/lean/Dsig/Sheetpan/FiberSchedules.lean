import Dsig.Sheetpan.FiberReading

/-! # `Dsig.Sheetpan.FiberSchedules`: the registered schedules meet `Good`, and shifts by their codes meet `Shifts` -/

namespace Dsig.Sheetpan.FibersSound

open Lean.Grind
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerify (twBases twiddle point foldPair foldFiber foldFiberGo Subspaces mulG)
open Dsig.Spine.BinPcsVerifyEval (mulG_eq ofLimb0_mul ofLimb0_add ofLimb0_one)
open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers
open Dsig.Sheetpan.Forest (P lin)
open Dsig.Sheetpan.ForestSound (tsum lin_eval limbs_zero)
open Dsig.Sheetpan.FoldCoset (G bits low row f f_add)

set_option autoImplicit false

attribute [local instance] instE

theorem good_of (n : Nat) (h : n < 2) : Good (.of n) := by
  rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
  · exact ⟨by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, by decide, by decide +kernel⟩

/-- The four shifts by their codes. `PanZk.Zkvm.CycleFibers.shifts` is the
    same of `ShiftOp`, the shifts that a key's rows have. -/
def codeOps (n : Nat) (x : UInt64) : UInt64 :=
  if n = 0 then x
  else if n % 256 = 1 then x <<< UInt64.ofNat (n / 256)
  else if n % 256 = 2 then x >>> UInt64.ofNat (n / 256)
  else if x.toNat.testBit 63 then 0xffffffffffffffff else 0

theorem codeOps_shifts : Shifts codeOps where
  id _ := rfl
  sll n x _ := by
    simp only [codeOps, sll, show (1 + 256 * n) % 256 = 1 by omega, show (1 + 256 * n) / 256 = n by omega,
      show 1 + 256 * n ≠ 0 by omega, ite_true, ite_false]
  srl n x _ := by
    simp only [codeOps, srl, show (2 + 256 * n) % 256 = 2 by omega, show (2 + 256 * n) / 256 = n by omega,
      show 2 + 256 * n ≠ 0 by omega, show (2 : Nat) ≠ 1 by decide, ite_true, ite_false]
  sar _ := rfl

#assert_std_axioms good_of codeOps_shifts

end Dsig.Sheetpan.FibersSound
