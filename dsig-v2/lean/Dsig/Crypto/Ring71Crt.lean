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

* `crt71_chunk_k`, `k < 35`: the kernel checks `sum_s x_s^d • col_s = X^d` in `K m71` for
  `4k <= d < 4k + 4`, one declaration per chunk. One declaration for all 140 degrees was killed at
  20 GB; a chunk starts from `x_s^(4k)` by `Nat.pow` and `X^(4k)` by `K.mulX` (`stFast`,
  `iterMulX`), which `stAt_eq_stFast` and `npow_X_eq_iterMulX` identify with `stAt` and `npow`.
* `crt71_mul`: hence for all `a, b` in `Fp61[X] / Phi_71` the circuit computes `a * b`
  (`Dsig.BinField.circ_eq_mul_of_chunks`; products of reduced elements have 139 coefficients, and
  the check covers 140 degrees).
* Rejected mutations: one column coefficient off by one, one point off by one, and the 128 slots
  of `<w_128>` without the coset (a modulus of degree 128 < 139) each fail chunk 0.
-/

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

theorem crt71_chunk_0 : chkLoop m71 4 (stFast crt71 (4 * 0)) (iterMulX m71 (4 * 0)) = true := by
  decide +kernel
theorem crt71_chunk_1 : chkLoop m71 4 (stFast crt71 (4 * 1)) (iterMulX m71 (4 * 1)) = true := by
  decide +kernel
theorem crt71_chunk_2 : chkLoop m71 4 (stFast crt71 (4 * 2)) (iterMulX m71 (4 * 2)) = true := by
  decide +kernel
theorem crt71_chunk_3 : chkLoop m71 4 (stFast crt71 (4 * 3)) (iterMulX m71 (4 * 3)) = true := by
  decide +kernel
theorem crt71_chunk_4 : chkLoop m71 4 (stFast crt71 (4 * 4)) (iterMulX m71 (4 * 4)) = true := by
  decide +kernel
theorem crt71_chunk_5 : chkLoop m71 4 (stFast crt71 (4 * 5)) (iterMulX m71 (4 * 5)) = true := by
  decide +kernel
theorem crt71_chunk_6 : chkLoop m71 4 (stFast crt71 (4 * 6)) (iterMulX m71 (4 * 6)) = true := by
  decide +kernel
theorem crt71_chunk_7 : chkLoop m71 4 (stFast crt71 (4 * 7)) (iterMulX m71 (4 * 7)) = true := by
  decide +kernel
theorem crt71_chunk_8 : chkLoop m71 4 (stFast crt71 (4 * 8)) (iterMulX m71 (4 * 8)) = true := by
  decide +kernel
theorem crt71_chunk_9 : chkLoop m71 4 (stFast crt71 (4 * 9)) (iterMulX m71 (4 * 9)) = true := by
  decide +kernel
theorem crt71_chunk_10 : chkLoop m71 4 (stFast crt71 (4 * 10)) (iterMulX m71 (4 * 10)) = true := by
  decide +kernel
theorem crt71_chunk_11 : chkLoop m71 4 (stFast crt71 (4 * 11)) (iterMulX m71 (4 * 11)) = true := by
  decide +kernel
theorem crt71_chunk_12 : chkLoop m71 4 (stFast crt71 (4 * 12)) (iterMulX m71 (4 * 12)) = true := by
  decide +kernel
theorem crt71_chunk_13 : chkLoop m71 4 (stFast crt71 (4 * 13)) (iterMulX m71 (4 * 13)) = true := by
  decide +kernel
theorem crt71_chunk_14 : chkLoop m71 4 (stFast crt71 (4 * 14)) (iterMulX m71 (4 * 14)) = true := by
  decide +kernel
theorem crt71_chunk_15 : chkLoop m71 4 (stFast crt71 (4 * 15)) (iterMulX m71 (4 * 15)) = true := by
  decide +kernel
theorem crt71_chunk_16 : chkLoop m71 4 (stFast crt71 (4 * 16)) (iterMulX m71 (4 * 16)) = true := by
  decide +kernel
theorem crt71_chunk_17 : chkLoop m71 4 (stFast crt71 (4 * 17)) (iterMulX m71 (4 * 17)) = true := by
  decide +kernel
theorem crt71_chunk_18 : chkLoop m71 4 (stFast crt71 (4 * 18)) (iterMulX m71 (4 * 18)) = true := by
  decide +kernel
theorem crt71_chunk_19 : chkLoop m71 4 (stFast crt71 (4 * 19)) (iterMulX m71 (4 * 19)) = true := by
  decide +kernel
theorem crt71_chunk_20 : chkLoop m71 4 (stFast crt71 (4 * 20)) (iterMulX m71 (4 * 20)) = true := by
  decide +kernel
theorem crt71_chunk_21 : chkLoop m71 4 (stFast crt71 (4 * 21)) (iterMulX m71 (4 * 21)) = true := by
  decide +kernel
theorem crt71_chunk_22 : chkLoop m71 4 (stFast crt71 (4 * 22)) (iterMulX m71 (4 * 22)) = true := by
  decide +kernel
theorem crt71_chunk_23 : chkLoop m71 4 (stFast crt71 (4 * 23)) (iterMulX m71 (4 * 23)) = true := by
  decide +kernel
theorem crt71_chunk_24 : chkLoop m71 4 (stFast crt71 (4 * 24)) (iterMulX m71 (4 * 24)) = true := by
  decide +kernel
theorem crt71_chunk_25 : chkLoop m71 4 (stFast crt71 (4 * 25)) (iterMulX m71 (4 * 25)) = true := by
  decide +kernel
theorem crt71_chunk_26 : chkLoop m71 4 (stFast crt71 (4 * 26)) (iterMulX m71 (4 * 26)) = true := by
  decide +kernel
theorem crt71_chunk_27 : chkLoop m71 4 (stFast crt71 (4 * 27)) (iterMulX m71 (4 * 27)) = true := by
  decide +kernel
theorem crt71_chunk_28 : chkLoop m71 4 (stFast crt71 (4 * 28)) (iterMulX m71 (4 * 28)) = true := by
  decide +kernel
theorem crt71_chunk_29 : chkLoop m71 4 (stFast crt71 (4 * 29)) (iterMulX m71 (4 * 29)) = true := by
  decide +kernel
theorem crt71_chunk_30 : chkLoop m71 4 (stFast crt71 (4 * 30)) (iterMulX m71 (4 * 30)) = true := by
  decide +kernel
theorem crt71_chunk_31 : chkLoop m71 4 (stFast crt71 (4 * 31)) (iterMulX m71 (4 * 31)) = true := by
  decide +kernel
theorem crt71_chunk_32 : chkLoop m71 4 (stFast crt71 (4 * 32)) (iterMulX m71 (4 * 32)) = true := by
  decide +kernel
theorem crt71_chunk_33 : chkLoop m71 4 (stFast crt71 (4 * 33)) (iterMulX m71 (4 * 33)) = true := by
  decide +kernel
theorem crt71_chunk_34 : chkLoop m71 4 (stFast crt71 (4 * 34)) (iterMulX m71 (4 * 34)) = true := by
  decide +kernel

theorem crt71_chunks : ∀ k, k < 35 →
    chkLoop m71 4 (stAt m71 crt71 (4 * k)) (npow (K.X m71) (4 * k)) = true := by
  intro k hk
  rw [stAt_eq_stFast, npow_X_eq_iterMulX]
  match k, hk with
  | 0, _ => exact crt71_chunk_0
  | 1, _ => exact crt71_chunk_1
  | 2, _ => exact crt71_chunk_2
  | 3, _ => exact crt71_chunk_3
  | 4, _ => exact crt71_chunk_4
  | 5, _ => exact crt71_chunk_5
  | 6, _ => exact crt71_chunk_6
  | 7, _ => exact crt71_chunk_7
  | 8, _ => exact crt71_chunk_8
  | 9, _ => exact crt71_chunk_9
  | 10, _ => exact crt71_chunk_10
  | 11, _ => exact crt71_chunk_11
  | 12, _ => exact crt71_chunk_12
  | 13, _ => exact crt71_chunk_13
  | 14, _ => exact crt71_chunk_14
  | 15, _ => exact crt71_chunk_15
  | 16, _ => exact crt71_chunk_16
  | 17, _ => exact crt71_chunk_17
  | 18, _ => exact crt71_chunk_18
  | 19, _ => exact crt71_chunk_19
  | 20, _ => exact crt71_chunk_20
  | 21, _ => exact crt71_chunk_21
  | 22, _ => exact crt71_chunk_22
  | 23, _ => exact crt71_chunk_23
  | 24, _ => exact crt71_chunk_24
  | 25, _ => exact crt71_chunk_25
  | 26, _ => exact crt71_chunk_26
  | 27, _ => exact crt71_chunk_27
  | 28, _ => exact crt71_chunk_28
  | 29, _ => exact crt71_chunk_29
  | 30, _ => exact crt71_chunk_30
  | 31, _ => exact crt71_chunk_31
  | 32, _ => exact crt71_chunk_32
  | 33, _ => exact crt71_chunk_33
  | 34, _ => exact crt71_chunk_34
  | k + 35, h => exact absurd h (by omega)

/-- **The 144-multiplication circuit of `ring71.rs` is the product of `Fp61[X] / Phi_71`.** -/
theorem crt71_mul (a b : K m71) :
    lin m71 crt71 (fun x => mul (peval x a.1) (peval x b.1)) = mul a b := by
  have hb : b.1 ≠ [] := fun h => by
    have := b.2; rw [h, m71_length] at this; exact absurd this (by decide)
  have := circ_eq_mul_of_chunks m71 crt71 4 35 crt71_chunks a.1 b.1 hb
    (by rw [a.2, b.2, m71_length]; decide)
  rwa [red_mk_val, red_mk_val] at this

/-! ## Mutations the check rejects -/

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
