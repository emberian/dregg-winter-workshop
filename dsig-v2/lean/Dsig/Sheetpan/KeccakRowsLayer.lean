-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.KeccakRowsSound
import Dsig.Piop.KeccakGkrVerify
import Dsig.BinField.ChallengeFieldAlg

/-! # The weight that the Keccak rows compute is the verifier's

`KeccakRowsSound.wiring_spec` says what the rows of `KeccakRows.wiring` compute for the weight of a layer's claim: a sum over
the 25 lanes of `eq(X)` batched with `β` (`weights`) times theta's columns at rho's rotations (`lanes`). `dot_eq`: that sum is
`Row.dot (.folded (eqA X) β) (look (eqA U))`, the value `KeccakGkrVerify.layerT` reads (`Row.Is.mle`: the multilinear
extension of the next layer's weights `wnextK X β` at `U`).

The verifier's tables are in the operations of a `LawfulIntegralDomain`, the rows' values in those of a `CommRing`; `Agree`
says that they are the same field of characteristic two. -/
namespace Dsig.Sheetpan.KeccakRowsLayer

open Dsig.Piop (CommRingOps LawfulIntegralDomain)
open Dsig.Piop.Twist (sumTo sumTo_congr sumTo_eq_zero sumTo_extend)
open Dsig.Crypto.BinaryGkrDovetail (eqTab sideLin srcs sideIdx sumTo_mul_split)
open Dsig.Crypto.DovetailBitLift (sumR)
open Dsig.Emit.MlDsa (kn rhoSrc keccakRho)
open Dsig.Piop.KeccakGkrVerify (Row side look eqA look_eqA)
open Dsig.Sheetpan.KeccakRowsSound (S S_congr S_add S_mul rot eqT eqT_append lane5 bit6 col lanes weights)
set_option autoImplicit false

variable {F : Type} [Lean.Grind.CommRing F] [LawfulIntegralDomain F]

/-- The verifier's operations on `F` are its ring's, and `F` has characteristic two. -/
structure Agree (F : Type) [Lean.Grind.CommRing F] [LawfulIntegralDomain F] : Prop where
  add : ∀ a b : F, CommRingOps.add a b = a + b
  mul : ∀ a b : F, CommRingOps.mul a b = a * b
  zero : (CommRingOps.zero : F) = 0
  one : (CommRingOps.one : F) = 1
  sub : ∀ a b : F, CommRingOps.sub a b = a - b
  char2 : ∀ x : F, x + x = 0

section Bin320
open Dsig.BinField

local instance : Lean.Grind.CommRing BinExt320 := ChallengeField.instGrindCommRingE bin320

/-- The field of the cycle's verifier, `GF(2^320)`, has one ring. -/
theorem agree_bin320 : Agree BinExt320 where
  add _ _ := rfl
  mul _ _ := rfl
  zero := rfl
  one := rfl
  sub _ _ := rfl
  char2 x := by
    have : Lean.Grind.IsCharP BinExt320 2 := ChallengeField.instIsCharPE bin320
    grind

end Bin320

theorem rho_eq : ∀ p, p < 25 → KeccakRows.rho.getD p 0 = (keccakRho.getD p 0).toNat % 64 := by decide

theorem piSrc_lt (j : Nat) (hj : j < 25) : Dsig.Emit.MlDsa.piSrc j < 25 := by
  unfold Dsig.Emit.MlDsa.piSrc; omega

variable (h : Agree F)
include h

theorem sumTo_S (f : Nat → F) : ∀ n, sumTo f n = S n f
  | 0 => h.zero
  | n + 1 => by
    show CommRingOps.add (sumTo f n) (f n) = S n f + f n
    rw [h.add, sumTo_S f n]

theorem eqTab_eqT : ∀ (rs : List F) (j : Nat), j < 2 ^ rs.length → eqTab rs j = eqT rs j
  | [], j, hj => by
    obtain rfl : j = 0 := by simp at hj; omega
    show (if 0 = 0 then CommRingOps.one else CommRingOps.zero) = (1 : F)
    rw [if_pos rfl, h.one]
  | r :: rs, j, hj => by
    have hl : 2 ^ (r :: rs).length = 2 * 2 ^ rs.length := by rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    show CommRingOps.mul (if j % 2 = 0 then CommRingOps.sub CommRingOps.one r else r) (eqTab rs (j / 2)) =
      (if j % 2 = 1 then r else 1 + r) * eqT rs (j / 2)
    rw [h.mul, eqTab_eqT rs (j / 2) (by omega)]
    by_cases e : j % 2 = 0
    · rw [if_pos e, if_neg (by omega), h.sub, h.one]
      have := h.char2 r
      grind
    · rw [if_neg e, if_pos (by omega)]

/-- `eq(X)` at bit `b` of lane `a`. -/
theorem eqTab_kn (X : Nat → F) (a b : Nat) (ha : a < 25) (hb : b < 64) :
    eqTab [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] (kn a b) = bit6 X b * lane5 X a := by
  rw [eqTab_eqT h _ _ (by simp only [kn, List.length_cons, List.length_nil]; omega)]
  show eqT ([X 0, X 1, X 2, X 3, X 4, X 5] ++ [X 6, X 7, X 8, X 9, X 10]) (64 * a + b) = _
  rw [eqT_append]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reducePow]
  rw [show (64 * a + b) % 64 = b by omega, show (64 * a + b) / 64 = a by omega]
  show eqT ([X 0, X 1, X 2] ++ [X 3, X 4, X 5]) b * _ = _
  rw [eqT_append]
  rfl

/-- **A lane's sources.** Bit `z` of lane `j` after theta, rho and pi is the parity of the eleven bits `srcs j z`; against
`eq(X)` on the bits and `eq(U)` on the sources, the sum over `z` is `lanes` at the lane that pi brings to `j`. -/
theorem lane_sum (X U : Nat → F) (j : Nat) (hj : j < 25) :
    S 64 (fun z => bit6 X z * sumR ((srcs j z).map
      (eqTab [U 0, U 1, U 2, U 3, U 4, U 5, U 6, U 7, U 8, U 9, U 10]))) = lanes X U (KeccakRows.piSrc j) := by
  have hp := piSrc_lt j hj
  rw [show KeccakRows.piSrc j = Dsig.Emit.MlDsa.piSrc j from rfl]
  unfold lanes rot
  rw [rho_eq _ hp]
  simp only [srcs, rhoSrc, List.map_cons, List.map_nil, sumR]
  generalize Dsig.Emit.MlDsa.piSrc j = p at hp ⊢
  have hr : (keccakRho.getD p 0).toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize (keccakRho.getD p 0).toNat % 64 = r at hr ⊢
  simp (disch := omega) only [eqTab_kn h]
  rw [S_mul, S_mul, ← S_add]
  refine S_congr fun z hz => ?_
  rw [show ((z + 64 - r) % 64 + 63) % 64 = (z + 64 - (r + 1) % 64) % 64 by omega,
    show (p + 4) % 5 = (p % 5 + 4) % 5 by omega, show (p + 1) % 5 = (p % 5 + 1) % 5 by omega]
  simp only [col, h.add, h.zero]
  grind

/-- One side of a layer: `Σ_row eq(X, row) · sideLin k eq(U) row` over the 2,048 rows. -/
theorem side_sum (X U : Nat → F) (k : Nat) :
    sumTo (fun row => CommRingOps.mul (eqTab [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] row)
      (sideLin k (eqTab [U 0, U 1, U 2, U 3, U 4, U 5, U 6, U 7, U 8, U 9, U 10]) row)) (2 ^ 11) =
      S 25 (fun i => lane5 X i * lanes X U (KeccakRows.piSrc (sideIdx k i))) := by
  have past : ∀ i, 25 ≤ i → sumTo (fun j => CommRingOps.mul (eqTab [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10]
      (j + 64 * i)) (sideLin k (eqTab [U 0, U 1, U 2, U 3, U 4, U 5, U 6, U 7, U 8, U 9, U 10]) (j + 64 * i))) 64 =
      CommRingOps.zero := by
    intro i hi
    refine sumTo_eq_zero _ fun z _ => ?_
    unfold sideLin
    rw [if_neg (show ¬ z + 64 * i < 1600 by omega)]
    exact Dsig.Piop.LawfulCommRing.mul_zero _
  rw [show (2 ^ 11 : Nat) = 64 * (25 + 7) from rfl, sumTo_mul_split, sumTo_extend 25 past 7, sumTo_S h]
  refine S_congr fun i hi => ?_
  rw [sumTo_S h]
  have hs : sideIdx k i < 25 := by unfold sideIdx; omega
  rw [← lane_sum h X U _ hs, S_mul]
  refine S_congr fun z hz => ?_
  rw [h.mul, show z + 64 * i = kn i z by unfold kn; omega, eqTab_kn h X i z hi hz]
  unfold sideLin
  rw [if_pos (show kn i z < 1600 by unfold kn; omega), show kn i z / 64 = i by unfold kn; omega,
    show kn i z % 64 = z by unfold kn; omega]
  grind

/-- **The weight of the rows is the verifier's**: `wiring_spec`'s sum is `Row.dot` of the folded row of `X` and `β` against
`eq(U)`. -/
theorem dot_eq (X U : Nat → F) (β : F) :
    (Row.folded (eqA [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10]) β).dot
        (look (eqA [U 0, U 1, U 2, U 3, U 4, U 5, U 6, U 7, U 8, U 9, U 10])) =
      S 25 (fun b => weights X β b * lanes X U (KeccakRows.piSrc b)) := by
  show CommRingOps.add (side _ _ 0) (CommRingOps.mul β (CommRingOps.add (side _ _ 1) (CommRingOps.mul β (side _ _ 2)))) = _
  unfold side
  rw [look_eqA, look_eqA, side_sum h, side_sum h, side_sum h, h.add, h.add, h.mul, h.mul]
  simp only [S, sideIdx, weights, KeccakRows.piSrc, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul]
  grind

#assert_std_axioms agree_bin320 rho_eq eqTab_eqT eqTab_kn lane_sum side_sum dot_eq

end Dsig.Sheetpan.KeccakRowsLayer
