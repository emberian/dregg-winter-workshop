import Dsig.Crypto.Ring71CrtCore

/-! Mutations the chunk check of `Dsig.Crypto.Ring71Crt` rejects. -/

namespace Dsig.BinField
set_option autoImplicit false
set_option Elab.async false
open Dsig.Piop CommRingOps LawfulCommRing


/-- `l` with `f` applied at index `i`. -/
def modAt {α : Type} (f : α → α) : Nat → List α → List α
  | _, [] => []
  | 0, a :: l => f a :: l
  | i + 1, a :: l => a :: modAt f i l

/-- Column 137 (a coset slot) with its coefficient 5 off by one fails chunk 0. -/
theorem chunk0_false_of_column_coefficient_off_by_one :
    chkLoop m71 4 (stFast (crt71Of crt71Pts (modAt (modAt (· + 1) 5) 137 crt71Cols)) 0)
      (iterMulX m71 0) = false := by
  decide +kernel

/-- The point of slot 3 off by one fails chunk 0. -/
theorem chunk0_false_of_point_off_by_one :
    chkLoop m71 4 (stFast (crt71Of (modAt (· + 1) 3 crt71Pts) crt71Cols) 0) (iterMulX m71 0) = false := by
  decide +kernel

/-- The 128 slots of `<w_128>` without the 16 coset slots fail chunk 0. -/
theorem chunk0_false_without_the_coset_slots :
    chkLoop m71 4 (stFast (crt71.take 128) 0) (iterMulX m71 0) = false := by
  decide +kernel

end Dsig.BinField
