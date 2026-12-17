-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3MaskContract
import Dreggference.Evm.P3WideField
import Dreggference.Evm.P3PolyNorm

/-!
# The gate field's mask basis and the word `maskBasis` computes

A mask field packs 192 table bits into one element of the gate field `F = GF(2^64)[Y]/(Y³+Y+1)`:
bit `j` is the monomial `X^(j % 64)` of limb `j / 64` (`gateBasis`, with `gX` the polynomial `X`
in limb 0 and `gY` the element `Y`). The AIR verifiers' `maskBasis` block computes, from the table
point `w`, the word `basisWord w m`: the six bit factors `1 + w_i (X^(2^i) + 1)`, the limb
coordinates' word `1 + lo + hi + lo hi + Y (lo + lo hi) + Y² (hi + lo hi)`, and the `m` high
word coordinates, multiplied in the order the block multiplies them.

* `rep_fac`, `rep_gY`, `rep_gY2`: the constants the block pushes are the packed words of
  `X^(2^i) + 1`, `Y` and `Y²`;
* `basisWord_eq`: `basisWord w m` is the bit contraction times the limb coordinates' contraction
  times the high coordinates' all-ones weight;
* `maskClosed_s03`, `maskClosed_exit`: the masks' closed form with the gate basis is
  `basisWord` times the combination of the seven field coordinates' equality table that
  `maskWeight` finishes with (`P3MaskClosed.maskClosed_layout`).
-/

namespace Dreggference.Evm.P3MaskBasis
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3MaskClosed
open Dreggference.Evm.P3GateField (F limbs)
open Dreggference.Evm.P3WideField (rep)
open Dreggference.Evm.P3PolyNorm (Px px_eq two_F)

/-- The polynomial `X` in limb 0. -/
def gX : F := limbs Dsig.BinField.GF2_64.X zero zero
/-- The extension generator `Y`. -/
def gY : F := limbs zero one zero

/-- Bit `j` of a mask field: `X^(j % 64) Y^(j / 64)`. -/
def gateBasis (j : Nat) : F := mul (ringPow gX (j % 64)) (ringPow gY (j / 64))

theorem rep_gY : rep gY = 4 := by decide +kernel
theorem rep_gY2 : rep (mul gY gY) = 16 := by decide +kernel
theorem rep_fac : ∀ i : Fin 6,
    rep (add (ringPow gX (2 ^ i.val)) one) = Dreggference.Evm.P3Wide.pack64 (1 <<< (1 <<< i.val)) ^^^ 1 := by
  decide +kernel

/-! ## The word `maskBasis` computes -/

/-- Bit factor `i`: `1 + w_i (X^(2^i) + 1)`. -/
def fac (w : List F) (i : Nat) : F := add one (mul (w.getD i zero) (add (ringPow gX (2 ^ i)) one))

/-- The six bit factors, multiplied left to right. -/
def bitsWord (w : List F) : F := (List.range 5).foldl (fun acc i => mul acc (fac w (i + 1))) (fac w 0)

/-- The limb coordinates' word. -/
def limbWord (w : List F) : F :=
  add (add one (add (w.getD 6 zero) (add (w.getD 7 zero) (mul (w.getD 6 zero) (w.getD 7 zero)))))
    (add (mul gY (add (w.getD 6 zero) (mul (w.getD 6 zero) (w.getD 7 zero))))
      (mul (mul gY gY) (add (w.getD 7 zero) (mul (w.getD 6 zero) (w.getD 7 zero)))))

/-- The word `maskBasis` leaves for a table point `w` with `m` high word coordinates. -/
def basisWord (w : List F) (m : Nat) : F :=
  (List.range m).foldl (fun acc i => mul acc (w.getD (15 + i) zero)) (mul (bitsWord w) (limbWord w))

theorem foldl_mul (h : Nat → F) : ∀ (l : List Nat) (a : F),
    l.foldl (fun acc i => mul acc (h i)) a = mul a ((l.map h).foldr mul one)
  | [], a => (LawfulCommRing.mul_one a).symm
  | i :: l, a => by
    rw [List.foldl_cons, foldl_mul h l, List.map_cons, List.foldr_cons, mul_assoc]

theorem tab_ones : ∀ H : List F, tab H (2 ^ H.length - 1) = H.foldr mul one
  | [] => rfl
  | x :: H => by
    rw [List.length_cons, tab_cons, if_pos (by have := Nat.one_le_two_pow (n := H.length); rw [Nat.pow_succ]; omega),
      show (2 ^ (H.length + 1) - 1) / 2 = 2 ^ H.length - 1 by rw [Nat.pow_succ]; omega, tab_ones H]
    rfl

theorem drop_range (w : List F) (o m : Nat) (hw : w.length = o + m) :
    w.drop o = (List.range m).map fun i => w.getD (o + i) zero := by
  apply List.ext_getElem
  · simp [hw]
  · intro i h1 h2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show o + i < w.length by simp at h1; omega), Option.getD_some]

/-- The limb contraction's terms as expressions in `lo`, `hi`, `Y` (variables 0, 1, 2). -/
def limbPx : Nat → Px
  | 0 => .m .o (.m (.a .o (.v 0)) (.m (.a .o (.v 1)) .o))
  | 1 => .m (.m (.v 2) .o) (.m (.v 0) (.m (.a .o (.v 1)) .o))
  | _ => .m (.m (.v 2) (.m (.v 2) .o)) (.m (.a .o (.v 0)) (.m (.v 1) .o))

/-- **The word `maskBasis` computes** is the bit contraction times the limb coordinates'
contraction times the high coordinates' all-ones weight. -/
theorem basisWord_eq (w : List F) (m : Nat) (hw : w.length = 15 + m) :
    basisWord w m = mul (bitPart (ringPow gX) (w.take 6))
      (mul (limbCoords (ringPow gY) (w.drop 6)) (tab ((w.drop 6).drop 9) (2 ^ m - 1))) := by
  have h6 : w.take 6 = [w.getD 0 zero, w.getD 1 zero, w.getD 2 zero, w.getD 3 zero, w.getD 4 zero,
      w.getD 5 zero] := by
    have := drop_range (w.take 6) 0 6 (by simp [hw]; omega)
    simp only [List.drop_zero] at this
    rw [this]
    simp [List.range_succ, List.getD_eq_getElem?_getD, List.getElem?_take]
  have h2 : (w.drop 6).take 2 = [w.getD 6 zero, w.getD 7 zero] := by
    have := drop_range ((w.drop 6).take 2) 0 2 (by simp [hw]; omega)
    simp only [List.drop_zero] at this
    rw [this]
    simp [List.range_succ, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  have hb : bitPart (ringPow gX) (w.take 6) = bitsWord w := by
    unfold bitPart
    rw [sumTo_congr (g := fun b => mul (ringPow gX (2 ^ 0 * b)) (tab (w.take 6) b)) 64 fun b _ => by
      rw [Nat.pow_zero, Nat.one_mul]]
    have := sum_pow_tab gX (w.take 6) 0
    rw [show (w.take 6).length = 6 by simp [hw]; omega] at this
    rw [this, h6]
    simp only [bitProd, bitsWord, fac, List.range_succ, List.range_zero, List.foldl, List.nil_append,
      List.cons_append, List.getD_eq_getElem?_getD, LawfulCommRing.mul_one]
    ac_rfl
  have hl : limbCoords (ringPow gY) (w.drop 6) = limbWord w := by
    unfold limbCoords limbWord
    rw [h2]
    exact px_eq two_F (fun i => [w.getD 6 zero, w.getD 7 zero, gY].getD i zero)
      (.a (.a (.a .z (limbPx 0)) (limbPx 1)) (limbPx 2))
      (.a (.a .o (.a (.v 0) (.a (.v 1) (.m (.v 0) (.v 1)))))
        (.a (.m (.v 2) (.a (.v 0) (.m (.v 0) (.v 1)))) (.m (.m (.v 2) (.v 2)) (.a (.v 1) (.m (.v 0) (.v 1))))))
      (by decide +kernel)
  have hh : tab ((w.drop 6).drop 9) (2 ^ m - 1) =
      ((List.range m).map fun i => w.getD (15 + i) zero).foldr mul one := by
    rw [List.drop_drop, show 6 + 9 = 15 from rfl, drop_range w 15 m hw, ← tab_ones,
      List.length_map, List.length_range]
  unfold basisWord
  rw [foldl_mul, hb, hl, hh, mul_assoc]

#assert_std_axioms rep_gY rep_gY2 rep_fac foldl_mul tab_ones basisWord_eq

/-! ## The masks' closed form with the gate basis -/

/-- The endpoint masks' and the round masks' combination of the field table `E` that
`maskWeight` multiplies by the basis word. -/
def maskTail (u : List F) (g e : F) (E : Nat → F) : F :=
  add (add (mul (add (mul (u.headD zero) (u.headD zero)) (u.headD zero)) (E 0))
      (mul g (add (mul (add (mul (u.headD zero) (u.headD zero)) (u.headD zero)) (E 1))
        (mul g (mul (add (mul (u.headD zero) (u.headD zero)) (u.headD zero)) (E 2))))))
    (mul e (blind (maskPacket E) 0 zero u))

/-- **The S03 masks' part as `maskWeight` evaluates it**: at a 22-coordinate table point `w`,
`basisWord w 7` times the combination of the field coordinates' (`w[8:15]`) equality table. -/
theorem maskClosed_s03 (u w : List F) (hu : u.length = 22) (hw : w.length = 22) (g e : F) :
    maskClosed gateBasis P3S03Program.maskAt 22 u g e (w.take 6) (w.drop 6) =
      mul (basisWord w 7) (maskTail u g e (tab ((w.drop 8).take 7))) := by
  have h := maskClosed_layout (ringPow gX) (ringPow gY) 7 22 (by decide) (by decide) u hu g e (w.take 6)
    (w.drop 6) (by simp [hw])
  rw [show (w.drop 6).drop 2 = w.drop 8 by rw [List.drop_drop]] at h
  rw [basisWord_eq w 7 (by rw [hw])]
  exact h

/-- **The ExitP masks' part as `maskWeight` evaluates it**: at a 20-coordinate table point `v`,
`basisWord v 5` times the combination of the field coordinates' (`v[8:15]`) equality table. -/
theorem maskClosed_exit (u v : List F) (hu : u.length = 20) (hv : v.length = 20) (g e : F) :
    maskClosed gateBasis P3ExitGraph.maskAt 20 u g e (v.take 6) (v.drop 6) =
      mul (basisWord v 5) (maskTail u g e (tab ((v.drop 8).take 7))) := by
  have h := maskClosed_layout (ringPow gX) (ringPow gY) 5 20 (by decide) (by decide) u hu g e (v.take 6)
    (v.drop 6) (by simp [hv])
  rw [show (v.drop 6).drop 2 = v.drop 8 by rw [List.drop_drop]] at h
  rw [basisWord_eq v 5 (by rw [hv])]
  exact h

#assert_std_axioms maskClosed_s03 maskClosed_exit

end Dreggference.Evm.P3MaskBasis
