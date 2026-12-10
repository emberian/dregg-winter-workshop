import Dsig.Crypto.Phi71Chal
import Dsig.BinField.BilinearEval
import Dsig.Crypto.Ring71CrtData

/-! The definitions and lemmas of `Dsig.Crypto.Ring71Crt` that its chunk checks share; see that
module for the result. -/

namespace Dsig.BinField

set_option autoImplicit false
set_option Elab.async false

open Dsig.Piop CommRingOps LawfulCommRing

/-- The circuit: `(x_s, col_s)` for the 144 slots. -/
def crt71Of (pts : List Nat) (cols : List (List Nat)) : List (Fp61 × K m71) :=
  (pts.zip cols).map fun e => (Fp61.ofNat e.1, mk71 e.2)

def crt71 : List (Fp61 × K m71) := crt71Of crt71Pts crt71Cols

theorem crt71_length : crt71.length = 144 := by decide +kernel

/-- The data has the shape the Rust maps produce: 144 points, 144 columns of exactly 70
coefficients, every number below `p61`. `mk71` pads or truncates and `zip` drops a tail, so
without this a malformed row would be normalized into some other circuit instead of being
rejected. -/
def crt71Shape (pts : List Nat) (cols : List (List Nat)) : Bool :=
  pts.length == 144 && cols.length == 144 && pts.all (· < p61) &&
    cols.all fun c => c.length == 70 && c.all (· < p61)

theorem crt71_data_shape : crt71Shape crt71Pts crt71Cols = true := by decide +kernel

/-- A column with a 71st coefficient, which `mk71` would silently drop, is refused. -/
theorem crt71Shape_false_of_column_with_71_entries :
    crt71Shape crt71Pts (crt71Cols.set 5 (crt71Col5 ++ [0])) = false := by decide +kernel

/-- A point equal to `p61`, which `Fp61.ofNat` would wrap to `0`, is refused. -/
theorem crt71Shape_false_of_point_equal_to_p61 :
    crt71Shape (crt71Pts.set 0 p61) crt71Cols = false := by decide +kernel

/-- A column coefficient equal to `p61`, which `mk71` would wrap to `0`, is refused. -/
theorem crt71Shape_false_of_coefficient_equal_to_p61 :
    crt71Shape crt71Pts (crt71Cols.set 9 (crt71Col9.set 4 p61)) = false := by decide +kernel

theorem m71_length : m71.low.length = 70 := rfl

/-- Powers in `Fp61` through the kernel's `Nat.pow`. -/
theorem npow_eq_ofNat_pow (x : Fp61) : ∀ d, npow x d = Fp61.ofNat (x.val ^ d)
  | 0 => Fp61.ext (by show 1 = 1 % p61; decide)
  | d + 1 => by
    rw [npow, npow_eq_ofNat_pow x d]
    apply Fp61.ext
    show (x.val * ((x.val ^ d) % p61)) % p61 = (x.val ^ (d + 1)) % p61
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ, Nat.mul_comm]

/-- The check state at degree `d`, with the powers computed by `Nat.pow`. -/
def stFast (pc : List (Fp61 × K m71)) (d : Nat) : List (Fp61 × Fp61 × K m71) :=
  pc.map fun e => (e.1, Fp61.ofNat (e.1.val ^ d), e.2)

theorem stAt_eq_stFast (pc : List (Fp61 × K m71)) (d : Nat) : stAt m71 pc d = stFast pc d := by
  simp only [stAt, stFast, npow_eq_ofNat_pow]


end Dsig.BinField
