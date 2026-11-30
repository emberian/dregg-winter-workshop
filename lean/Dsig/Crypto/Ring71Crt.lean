import Dsig.Crypto.Phi71Chal
import Dsig.BinField.BilinearEval
import Dsig.Crypto.Ring71CrtData

/-!
# `Dsig.Crypto.Ring71Crt` — the 144-slot product circuit of `ring71.rs` is the product of `Phi_71`

`crt_forward` evaluates a reduced element at 144 points (`<w_128>` and the coset `w_2048 <w_16>`),
the slots are multiplied pointwise, and `crt_reduce` maps the 144 slots back to 70 coefficients.
`Dsig.Crypto.Ring71CrtData` holds the points and the columns `crt_reduce(e_s)`, generated from the
Rust maps by `ring71::tests::crt_certificate_is_the_lean_data`, which also checks that the Rust
maps are those data on a basis (both are linear).

* `crt71_check`: the kernel runs `crtCheck` on the data, `sum_s x_s^d • col_s = X^d` in
  `K m71` for `d < 139`.
* `crt71_mul`: hence for all `a, b` in `Fp61[X] / Phi_71` the circuit computes `a * b`
  (`Dsig.BinField.circ_eq_mul`; products of reduced elements have 139 coefficients).
* Teeth: one column coefficient off by one, one point off by one, and the 128 slots of
  `<w_128>` alone (a modulus of degree 128 < 139) each fail the check.
-/

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

/-- The circuit: `(x_s, col_s)` for the 144 slots. -/
def crt71Of (pts : List Nat) (cols : List (List Nat)) : List (Fp61 × K m71) :=
  (pts.zip cols).map fun e => (Fp61.ofNat e.1, mk71 e.2)

def crt71 : List (Fp61 × K m71) := crt71Of crt71Pts crt71Cols

theorem crt71_length : crt71.length = 144 := by decide

theorem crt71_check : crtCheck m71 crt71 139 = true := by decide +kernel

theorem m71_length : m71.low.length = 70 := rfl

/-- **The 144-multiplication circuit of `ring71.rs` is the product of `Fp61[X] / Phi_71`.** -/
theorem crt71_mul (a b : K m71) :
    lin m71 crt71 (fun x => mul (peval x a.1) (peval x b.1)) = mul a b := by
  have hb : b.1 ≠ [] := fun h => by have := b.2; rw [h, m71_length] at this; exact absurd this (by decide)
  have := circ_eq_mul m71 crt71 139 crt71_check a.1 b.1 hb (by rw [a.2, b.2, m71_length]; decide)
  rwa [red_mk_val, red_mk_val] at this

/-! ## Teeth -/

/-- `l` with `f` applied at index `i`. -/
def modAt {α : Type} (f : α → α) : Nat → List α → List α
  | _, [] => []
  | 0, a :: l => f a :: l
  | i + 1, a :: l => a :: modAt f i l

/-- Column 137 (a coset slot) with its coefficient 5 off by one. -/
theorem tooth_crt71_column_off_by_one :
    crtCheck m71 (crt71Of crt71Pts (modAt (modAt (· + 1) 5) 137 crt71Cols)) 139 = false := by
  decide +kernel

/-- The point of slot 3 off by one. -/
theorem tooth_crt71_point_off_by_one :
    crtCheck m71 (crt71Of (modAt (· + 1) 3 crt71Pts) crt71Cols) 139 = false := by
  decide +kernel

/-- Without the 16 coset slots the circuit is wrong. -/
theorem tooth_crt71_without_the_coset :
    crtCheck m71 (crt71.take 128) 139 = false := by
  decide +kernel

end Dsig.BinField
