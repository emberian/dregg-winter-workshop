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
open Dsig.Piop.Twist (sumTo sumTo_congr sumTo_eq_zero sumTo_extend foldLow foldAll mle)
open Dsig.Crypto.BinaryGkrDovetail (eqTab sideLin sideT wnextK srcs sideIdx sumTo_mul_split sumTo_split rcTab rcBit)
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

/-- A bit as `0` or `1` of `F`. -/
def bitF (b : Bool) : F := if b then 1 else 0

theorem bitF_false : (bitF false : F) = 0 := rfl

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

/-- One side of a layer against any `v`: `Σ_row eq(X, row) · sideLin k v row` over the 2,048 rows, by lane and bit. -/
theorem side_gen (X v : Nat → F) (k : Nat) :
    sumTo (fun row => CommRingOps.mul (eqTab [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] row) (sideLin k v row))
        (2 ^ 11) =
      S 25 (fun i => lane5 X i * S 64 fun z => bit6 X z * sumR ((srcs (sideIdx k i) z).map v)) := by
  have past : ∀ i, 25 ≤ i → sumTo (fun j => CommRingOps.mul (eqTab [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10]
      (j + 64 * i)) (sideLin k v (j + 64 * i))) 64 = CommRingOps.zero := by
    intro i hi
    refine sumTo_eq_zero _ fun z _ => ?_
    unfold sideLin
    rw [if_neg (show ¬ z + 64 * i < 1600 by omega)]
    exact Dsig.Piop.LawfulCommRing.mul_zero _
  rw [show (2 ^ 11 : Nat) = 64 * (25 + 7) from rfl, sumTo_mul_split, sumTo_extend 25 past 7, sumTo_S h]
  refine S_congr fun i hi => ?_
  rw [sumTo_S h, S_mul]
  refine S_congr fun z hz => ?_
  rw [h.mul, show z + 64 * i = kn i z by unfold kn; omega, eqTab_kn h X i z hi hz]
  unfold sideLin
  rw [if_pos (show kn i z < 1600 by unfold kn; omega), show kn i z / 64 = i by unfold kn; omega,
    show kn i z % 64 = z by unfold kn; omega]
  grind

omit h in
theorem sideIdx_lt (k i : Nat) (hi : i < 25) : sideIdx k i < 25 := by unfold sideIdx; omega

/-- One side of a layer against `eq(U)`. -/
theorem side_sum (X U : Nat → F) (k : Nat) :
    sumTo (fun row => CommRingOps.mul (eqTab [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] row)
      (sideLin k (eqTab [U 0, U 1, U 2, U 3, U 4, U 5, U 6, U 7, U 8, U 9, U 10]) row)) (2 ^ 11) =
      S 25 (fun i => lane5 X i * lanes X U (KeccakRows.piSrc (sideIdx k i))) := by
  rw [side_gen h]
  exact S_congr fun i hi => by rw [lane_sum h X U _ (sideIdx_lt k i hi)]

omit h [LawfulIntegralDomain F] in
/-- The three sides batched by `β`, regrouped by the lane that each side reads: `weights`. -/
theorem reindex (X G : Nat → F) (β : F) :
    (S 25 fun i => lane5 X i * G (sideIdx 0 i)) +
        β * ((S 25 fun i => lane5 X i * G (sideIdx 1 i)) + β * S 25 fun i => lane5 X i * G (sideIdx 2 i)) =
      S 25 fun b => weights X β b * G b := by
  simp only [S, sideIdx, weights, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul]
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
  exact reindex X (fun j => lanes X U (KeccakRows.piSrc j)) β

/-! ## The weights at the bits of lane 0 -/

theorem piInv : ∀ a, a < 25 → ((List.range 25).find? fun i => KeccakRows.piSrc i = a).getD 0 =
    a / 5 + 5 * ((2 * (a % 5 + 5 - a / 5)) % 5) := by decide

omit h in
theorem S_single (a : F) (c : Nat) : ∀ n, c < n → (S n fun b => if b = c then a else 0) = a
  | 0, hc => absurd hc (Nat.not_lt_zero _)
  | n + 1, hc => by
    rw [S]
    by_cases e : c = n
    · subst e
      rw [S_congr (g := fun _ => (0 : F)) fun b hb => if_neg (by omega), KeccakRowsSound.S_zero, if_pos rfl]
      grind
    · rw [S_single a c n (by omega), if_neg (Ne.symm e)]
      grind

omit h in
/-- One bit of a lane survives a rotated delta. -/
theorem bit_single (f : Nat → F) (r z : Nat) (hr : r < 64) (hz : z < 64) :
    (S 64 fun b => f b * if (b + 64 - r) % 64 = z then 1 else 0) = f ((z + r) % 64) := by
  rw [S_congr (g := fun b => if b = (z + r) % 64 then f ((z + r) % 64) else 0) fun b hb => ?_]
  · exact S_single _ _ 64 (Nat.mod_lt _ (by decide))
  · by_cases e : b = (z + r) % 64
    · rw [if_pos (by omega), if_pos e, e]; grind
    · rw [if_neg (by omega), if_neg e]; grind

/-- The sources of bit `b` of lane `j` against the delta at bit `z` of lane 0: at most the three that lie in lane 0. -/
theorem delta_sum (j b z : Nat) (hz : z < 64) :
    sumR ((srcs j b).map fun s => if s = z then (CommRingOps.one : F) else CommRingOps.zero) =
      (if Dsig.Emit.MlDsa.piSrc j = 0 then (1 : F) else 0) * (if rhoSrc (Dsig.Emit.MlDsa.piSrc j) b = z then 1 else 0) +
      (if (Dsig.Emit.MlDsa.piSrc j % 5 + 4) % 5 = 0 then (1 : F) else 0) *
        (if rhoSrc (Dsig.Emit.MlDsa.piSrc j) b = z then 1 else 0) +
      (if (Dsig.Emit.MlDsa.piSrc j % 5 + 1) % 5 = 0 then (1 : F) else 0) *
        (if (rhoSrc (Dsig.Emit.MlDsa.piSrc j) b + 63) % 64 = z then 1 else 0) := by
  have hrs : ∀ p b, rhoSrc p b < 64 := fun p b => Nat.mod_lt _ (by decide)
  have kn0 : ∀ a e, e < 64 → (kn a e = z ↔ a = 0 ∧ e = z) := fun a e he => by unfold kn; omega
  have one : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (if P ∧ Q then (1 : F) else 0) =
      (if P then (1 : F) else 0) * (if Q then 1 else 0) := by
    intro P Q _ _; by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq] <;> grind
  simp only [srcs, List.map_cons, List.map_nil, sumR, h.add, h.zero, h.one]
  simp only [kn0 _ _ (hrs _ _), kn0 _ _ (Nat.mod_lt _ (by decide : 0 < 64)), one]
  simp only [show ∀ c, ¬ (c + 5 = 0) from fun c => by omega, show ∀ c, ¬ (c + 10 = 0) from fun c => by omega,
    show ∀ c, ¬ (c + 15 = 0) from fun c => by omega, show ∀ c, ¬ (c + 20 = 0) from fun c => by omega, if_false]
  grind

omit h in
theorem rho_lt : ∀ p, p < 25 → KeccakRows.rho.getD p 0 < 64 := by decide

/-- A lane's bits against the delta at bit `z` of lane 0: the bits of `eq(X)` that rho brings to `z`, in the lanes whose
theta reads lane 0. -/
theorem lane_delta (X : Nat → F) (j z : Nat) (hj : j < 25) (hz : z < 64) :
    (S 64 fun b => bit6 X b * sumR ((srcs j b).map fun s => if s = z then (CommRingOps.one : F) else CommRingOps.zero)) =
      (if Dsig.Emit.MlDsa.piSrc j = 0 then (1 : F) else 0) *
          bit6 X ((z + KeccakRows.rho.getD (Dsig.Emit.MlDsa.piSrc j) 0) % 64) +
        (if (Dsig.Emit.MlDsa.piSrc j % 5 + 4) % 5 = 0 then (1 : F) else 0) *
          bit6 X ((z + KeccakRows.rho.getD (Dsig.Emit.MlDsa.piSrc j) 0) % 64) +
        (if (Dsig.Emit.MlDsa.piSrc j % 5 + 1) % 5 = 0 then (1 : F) else 0) *
          bit6 X (((z + 1) % 64 + KeccakRows.rho.getD (Dsig.Emit.MlDsa.piSrc j) 0) % 64) := by
  have hp := piSrc_lt j hj
  have dz := fun b => delta_sum h j b z hz
  simp only [dz]
  unfold rhoSrc
  rw [← rho_eq _ hp]
  have hr := rho_lt _ hp
  generalize KeccakRows.rho.getD (Dsig.Emit.MlDsa.piSrc j) 0 = r at hr ⊢
  generalize (if Dsig.Emit.MlDsa.piSrc j = 0 then (1 : F) else 0) = A
  generalize (if (Dsig.Emit.MlDsa.piSrc j % 5 + 4) % 5 = 0 then (1 : F) else 0) = B
  generalize (if (Dsig.Emit.MlDsa.piSrc j % 5 + 1) % 5 = 0 then (1 : F) else 0) = C
  have e3 : ∀ b, (((b + 64 - r) % 64 + 63) % 64 = z) = ((b + 64 - r) % 64 = (z + 1) % 64) := fun b => propext (by omega)
  simp only [e3]
  rw [S_congr (g := fun b => A * (bit6 X b * if (b + 64 - r) % 64 = z then 1 else 0) +
      B * (bit6 X b * if (b + 64 - r) % 64 = z then 1 else 0) +
      C * (bit6 X b * if (b + 64 - r) % 64 = (z + 1) % 64 then 1 else 0)) fun b _ => by grind]
  rw [S_add, S_add, ← S_mul, ← S_mul, ← S_mul, bit_single _ r z hr hz, bit_single _ r _ hr (Nat.mod_lt _ (by decide))]

omit h in
/-- The places that theta's parity at bit `z` of lane 0 reads, moved by rho and pi. -/
theorem moved_reads (z : Nat) : (KeccakRows.reads z).map KeccakRows.moved =
    [(0, (z + 0) % 64), (10, (z + 1) % 64), (15, ((z + 1) % 64 + 27) % 64), (1, (z + 44) % 64),
      (6, ((z + 1) % 64 + 20) % 64), (17, (z + 10) % 64), (22, ((z + 1) % 64 + 39) % 64), (8, (z + 45) % 64),
      (13, ((z + 1) % 64 + 8) % 64), (24, (z + 2) % 64), (4, ((z + 1) % 64 + 14) % 64)] := rfl

/-- **The next layer's weight at bit `z` of lane 0** is what the rows add up for it: the lane weights at the eleven moved
places that theta's parity at `z` reads, times `eq(X)` on their bits. -/
theorem wnext_eq (X : Nat → F) (β : F) (z : Nat) (hz : z < 64) :
    wnextK [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] β z =
      (((KeccakRows.reads z).map KeccakRows.moved).map fun q => weights X β q.1 * bit6 X q.2).foldl (· + ·) 0 := by
  have hs : ∀ k, sideT k (eqTab [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10]) z =
      S 25 (fun i => lane5 X i * S 64 fun b => bit6 X b *
        sumR ((srcs (sideIdx k i) b).map fun s => if s = z then (CommRingOps.one : F) else CommRingOps.zero)) := by
    intro k
    rw [← side_gen h X _ k]
    unfold sideT sideLin
    refine sumTo_congr _ fun row _ => ?_
    by_cases hr : row < 1600
    · rw [if_pos hr, if_pos hr]
    · rw [if_neg hr, if_neg hr]; exact (Dsig.Piop.LawfulCommRing.mul_zero _).symm
  unfold wnextK
  rw [hs, hs, hs, h.add, h.add, h.mul, h.mul, reindex X (fun j => S 64 fun b => bit6 X b *
    sumR ((srcs j b).map fun s => if s = z then (CommRingOps.one : F) else CommRingOps.zero)) β,
    S_congr fun j hj => by rw [lane_delta h X j z hj hz]]
  rw [moved_reads]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, S, Dsig.Emit.MlDsa.piSrc, KeccakRows.rho,
    List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceEqDiff,
    reduceIte, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hz]
  grind

/-- **The round constant's term**: against the round constant `rc` of a layer, whose bits lie at `rcBits`, the folded row
is the sum over those bits of the bit times what the rows add up for it (`KeccakRowsSound.constantWeights_spec`). -/
theorem rc_dot (X : Nat → F) (β : F) (rc : UInt64)
    (hrc : ∀ z, z < 64 → z ∉ KeccakRows.rcBits → rc.toNat.testBit z = false) :
    (Row.folded (eqA [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10]) β).dot (rcTab rc) =
      S 7 fun i => bitF (rc.toNat.testBit (KeccakRows.rcBits.getD i 0)) *
        (((KeccakRows.reads (KeccakRows.rcBits.getD i 0)).map KeccakRows.moved).map fun q =>
          weights X β q.1 * bit6 X q.2).foldl (· + ·) 0 := by
  have past : ∀ i, i < 1984 → CommRingOps.mul (wnextK [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] β (64 + i))
      (rcTab rc (64 + i)) = CommRingOps.zero := by
    intro i _
    unfold rcTab rcBit
    split
    · rw [decide_eq_false (show ¬ (64 + i) / 64 = 0 by omega), Bool.false_and]
      exact Dsig.Piop.LawfulCommRing.mul_zero _
    · exact Dsig.Piop.LawfulCommRing.mul_zero _
  rw [(Row.Is.folded [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] β).dot,
    show (2 ^ 11 : Nat) = 64 + 1984 from rfl, sumTo_split, sumTo_eq_zero 1984 past, h.add, h.zero, sumTo_S h]
  rw [S_congr (g := fun j => wnextK [X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] β j *
      bitF (rc.toNat.testBit j)) fun j hj => ?_]
  · have hb : ∀ i, i < 7 → KeccakRows.rcBits.getD i 0 < 64 := by decide
    rw [S_congr (n := 7) fun i hi => by rw [← wnext_eq h X β _ (hb i hi)]]
    simp (disch := decide) only [S, hrc, bitF_false, KeccakRows.rcBits, List.getD_cons_succ, List.getD_cons_zero]
    grind
  · unfold rcTab rcBit Dsig.Piop.Twist.bitVal bitF
    rw [if_pos (by omega), decide_eq_true (show j / 64 = 0 by omega), Bool.true_and, Nat.mod_eq_of_lt hj, h.mul]
    split
    · rw [h.one]
    · rw [h.zero]

/-! ## The rest of a layer, in the verifier's terms -/

theorem pw_eq (x : F) : ∀ c, Dsig.Piop.KeccakGkrRound.pw x c = x ^ c
  | 0 => by rw [Lean.Grind.Semiring.pow_zero]; exact h.one
  | c + 1 => by
    show CommRingOps.mul (Dsig.Piop.KeccakGkrRound.pw x c) x = _
    rw [h.mul, pw_eq x c, Lean.Grind.Semiring.pow_succ]

/-- **The packing weights**: `placeW` is the sum of the powers that `EMBED[i]`'s bits choose (`KeccakRowsSound.embed_val`). -/
theorem placeW_eq (x : F) (i : Nat) : Dsig.Piop.KeccakGkrRound.placeW x i =
    S 24 fun c => if (Dsig.Piop.KeccakRmfe.EMBED.getD i 0).testBit c then x ^ c else 0 := by
  unfold Dsig.Piop.KeccakGkrRound.placeW Dsig.Piop.KeccakGkrRound.evN
  rw [sumTo_S h]
  refine S_congr fun c _ => ?_
  rw [h.mul, pw_eq h]
  unfold Dsig.Piop.Twist.bitVal
  split
  · rw [h.one]; grind
  · rw [h.zero]; grind

/-- **The product polynomial at `s`**: the verifier's Horner evaluation is the sum `KeccakRowsSound.horner_spec` states. -/
theorem evalCoeffs_eq (x : F) : ∀ us : List F,
    Dsig.Piop.UniPoly.evalCoeffs us x = S us.length fun c => us.getD c 0 * x ^ c
  | [] => h.zero
  | u :: us => by
    show CommRingOps.add u (CommRingOps.mul x (Dsig.Piop.UniPoly.evalCoeffs us x)) = _
    rw [h.add, h.mul, evalCoeffs_eq x us, List.length_cons, KeccakRowsSound.S_succ_left, S_mul]
    have : (S us.length fun j => (u :: us).getD (j + 1) 0 * x ^ (j + 1)) =
        S us.length fun j => x * (us.getD j 0 * x ^ j) :=
      S_congr fun j _ => by simp only [List.getD_cons_succ, Lean.Grind.Semiring.pow_succ]; grind
    rw [this]
    simp only [List.getD_cons_zero, Lean.Grind.Semiring.pow_zero]
    grind

omit h [LawfulIntegralDomain F] in
theorem S_swap (m n : Nat) (f : Nat → Nat → F) : (S m fun i => S n fun j => f i j) = S n fun j => S m fun i => f i j := by
  induction m with
  | zero =>
    show (0 : F) = S n fun _ => 0
    exact (KeccakRowsSound.S_zero n).symm
  | succ m ih =>
    show (S m fun i => S n fun j => f i j) + (S n fun j => f m j) = S n fun j => (S m fun i => f i j) + f m j
    rw [ih, S_add]

/-- **The projection**: the verifier's `Σ_k U_k π_k(μ)` is the rows' `Σ_i μ_i Σ_{c ∈ PROJECT[i]} U_c`. -/
theorem proj_eq (U mu : Nat → F) :
    (S 47 fun k => U k * Dsig.Piop.KeccakGkrRound.proj 16 mu k) =
      S 16 fun i => mu i * S 47 fun c => if (Dsig.Piop.KeccakRmfe.PROJECT.getD i 0).testBit c then U c else 0 := by
  unfold Dsig.Piop.KeccakGkrRound.proj
  have hp : ∀ k, sumTo (fun i => CommRingOps.mul (mu i) (Dsig.Piop.Twist.bitVal
      ((Dsig.Piop.KeccakRmfe.PROJECT.getD i 0).testBit k))) 16 =
      S 16 fun i => mu i * if (Dsig.Piop.KeccakRmfe.PROJECT.getD i 0).testBit k then 1 else 0 := fun k => by
    rw [sumTo_S h]
    refine S_congr fun i _ => ?_
    rw [h.mul]
    unfold Dsig.Piop.Twist.bitVal
    split <;> simp [*, h.one, h.zero]
  simp only [hp, S_mul]
  rw [S_swap]
  refine S_congr fun i _ => S_congr fun c _ => ?_
  split <;> grind

/-! ## The top claim and the input reduction, in the verifier's terms -/

omit h [LawfulIntegralDomain F] in
/-- `eqT` as a product over the bits of its index, low bit first. -/
theorem eqT_bits : ∀ (rs : List F) (z : Nat),
    eqT rs z = ((List.range rs.length).map fun i => if z.testBit i then rs.getD i 0 else 1 + rs.getD i 0).foldr (· * ·) 1
  | [], _ => rfl
  | r :: rs, z => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.foldr_cons, List.map_map]
    show (if z % 2 = 1 then r else 1 + r) * eqT rs (z / 2) = _
    rw [eqT_bits rs (z / 2)]
    congr 1
    · by_cases e : z % 2 = 1 <;> simp [Nat.testBit_zero, e]
    · congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, List.getD_cons_succ, Nat.testBit_succ]

/-- **The top claim's round constant**: the top row against `rcTab rc` is the sum of `eq(r)` over `rc`'s bits. -/
theorem top_rc (r : Nat → F) (rc : UInt64) :
    (Row.top (eqA [r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9, r 10])).dot (rcTab rc) =
      S 64 fun z => if rc.toNat.testBit z then eqT [r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9, r 10] z else 0 := by
  have past : ∀ i, i < 1984 → (if 64 + i < 1600 then CommRingOps.mul (look (eqA [r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8,
      r 9, r 10]) (64 + i)) (rcTab rc (64 + i)) else CommRingOps.zero) = CommRingOps.zero := by
    intro i _
    split
    · unfold rcTab rcBit
      rw [if_pos (by assumption), decide_eq_false (show ¬ (64 + i) / 64 = 0 by omega), Bool.false_and]
      exact Dsig.Piop.LawfulCommRing.mul_zero _
    · rfl
  simp only [Row.dot]
  rw [show (2 ^ 11 : Nat) = 64 + 1984 from rfl, sumTo_split, sumTo_eq_zero 1984 past, h.add, h.zero, sumTo_S h,
    show ∀ x : F, x + 0 = x from fun x => by grind]
  refine S_congr fun z hz => ?_
  rw [if_pos (by omega), look_eqA, h.mul, eqTab_eqT h _ _ (by simp; omega)]
  unfold rcTab rcBit Dsig.Piop.Twist.bitVal
  rw [if_pos (by omega), decide_eq_true (show z / 64 = 0 by omega), Bool.true_and, Nat.mod_eq_of_lt hz]
  split
  · rw [h.one]; grind
  · rw [h.zero]; grind

omit [Lean.Grind.CommRing F] h in
theorem mle_congr (v v' : Nat → F) (ts : List F) (hv : ∀ k, k < 2 ^ ts.length → v k = v' k) : mle v ts = mle v' ts := by
  rw [Dsig.Crypto.BinaryGkrDovetail.mle_eq_sum, Dsig.Crypto.BinaryGkrDovetail.mle_eq_sum]
  exact sumTo_congr _ fun k hk => by rw [hv k hk]

/-- **The input reduction's fold**: halving the table of `mu` by each point in turn is its multilinear extension. -/
theorem halve_mle : ∀ (ts mu : List F), mu.length = 2 ^ ts.length →
    (ts.foldl (fun f t => KeccakRowsSound.halveV t f) mu).getD 0 0 = mle (fun k => mu.getD k 0) ts
  | [], mu, _ => rfl
  | t :: ts, mu, hl => by
    rw [List.foldl_cons]
    have hl' : (KeccakRowsSound.halveV t mu).length = 2 ^ ts.length := by
      simp [KeccakRowsSound.halveV, hl, Nat.pow_succ]
    rw [halve_mle ts _ hl']
    show _ = foldAll (foldLow _ t) ts 0
    refine mle_congr _ _ ts fun k hk => ?_
    have hk' : k < mu.length / 2 := by rw [hl, List.length_cons, Nat.pow_succ]; omega
    simp only [KeccakRowsSound.halveV, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk',
      Option.map_some, Option.getD_some, foldLow, h.add, h.mul, h.sub]
    have := h.char2 (mu[2 * k + 1]?.getD 0)
    have := h.char2 (mu[2 * k]?.getD 0)
    grind

/-! ## The top claim's weight on the 1,600 places -/

omit h [LawfulIntegralDomain F] in
theorem S_split (f : Nat → F) (a : Nat) : ∀ b, S (a + b) f = S a f + S b fun i => f (a + i)
  | 0 => by show S a f = S a f + 0; grind
  | b + 1 => by
    show S (a + b) f + f (a + b) = S a f + (S b (fun i => f (a + i)) + f (a + b))
    rw [S_split f a b]; grind

omit h [LawfulIntegralDomain F] in
theorem S_even_odd (f : Nat → F) : ∀ m, S (2 * m) f = (S m fun j => f (2 * j)) + S m fun j => f (2 * j + 1)
  | 0 => by show (0 : F) = 0 + 0; grind
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    show S (2 * m) f + f (2 * m) + f (2 * m + 1) = (S m (fun j => f (2 * j)) + f (2 * m)) + (S m (fun j => f (2 * j + 1)) + f (2 * m + 1))
    rw [S_even_odd f m]; grind

/-- `Σ_j eq(r, j) eq(x, j)` over the cube: `Π (1 + r_i + x_i)` in characteristic two. -/
theorem eqT_dot : ∀ (rs xs : List F), rs.length = xs.length →
    (S (2 ^ rs.length) fun j => eqT rs j * eqT xs j) =
      ((List.range rs.length).map fun i => 1 + rs.getD i 0 + xs.getD i 0).foldr (· * ·) 1
  | [], [], _ => by show (0 : F) + eqT [] 0 * eqT [] 0 = 1; simp [eqT]; grind
  | [], _ :: _, hl => absurd hl (by simp)
  | _ :: _, [], hl => absurd hl (by simp)
  | r :: rs, x :: xs, hl => by
    have hl' : rs.length = xs.length := by simpa using hl
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, S_even_odd]
    have e0 : (S (2 ^ rs.length) fun j => eqT (r :: rs) (2 * j) * eqT (x :: xs) (2 * j)) =
        (1 + r) * (1 + x) * S (2 ^ rs.length) fun j => eqT rs j * eqT xs j := by
      rw [S_mul]; exact S_congr fun j _ => by
        show (if 2 * j % 2 = 1 then r else 1 + r) * eqT rs (2 * j / 2) * ((if 2 * j % 2 = 1 then x else 1 + x) * eqT xs (2 * j / 2)) = _
        rw [if_neg (by omega), if_neg (by omega), show 2 * j / 2 = j by omega]; grind
    have e1 : (S (2 ^ rs.length) fun j => eqT (r :: rs) (2 * j + 1) * eqT (x :: xs) (2 * j + 1)) =
        r * x * S (2 ^ rs.length) fun j => eqT rs j * eqT xs j := by
      rw [S_mul]; exact S_congr fun j _ => by
        show (if (2 * j + 1) % 2 = 1 then r else 1 + r) * eqT rs ((2 * j + 1) / 2) *
          ((if (2 * j + 1) % 2 = 1 then x else 1 + x) * eqT xs ((2 * j + 1) / 2)) = _
        rw [if_pos (by omega), if_pos (by omega), show (2 * j + 1) / 2 = j by omega]; grind
    rw [e0, e1, eqT_dot rs xs hl', List.range_succ_eq_map, List.map_cons, List.foldr_cons, List.map_map]
    have : ((List.range rs.length).map ((fun i => 1 + (r :: rs).getD i 0 + (x :: xs).getD i 0) ∘ Nat.succ)) =
        (List.range rs.length).map fun i => 1 + rs.getD i 0 + xs.getD i 0 :=
      List.map_congr_left fun i _ => by simp
    rw [this]
    simp only [List.getD_cons_zero]
    have := h.char2 (r * x)
    grind

/-- A block of `2^n` places at `c 2^n`: the low bits run over the cube, the high ones are `c`'s. -/
theorem block_sum (a b a' b' : List F) (c : Nat) (hl : a.length = a'.length) :
    (S (2 ^ a.length) fun i => eqT (a ++ b) (c * 2 ^ a.length + i) * eqT (a' ++ b') (c * 2 ^ a.length + i)) =
      ((List.range a.length).map fun i => 1 + a.getD i 0 + a'.getD i 0).foldr (· * ·) 1 * (eqT b c * eqT b' c) := by
  rw [← eqT_dot h a a' hl, show ((S (2 ^ a.length) fun j => eqT a j * eqT a' j) * (eqT b c * eqT b' c)) =
    (eqT b c * eqT b' c) * S (2 ^ a.length) (fun j => eqT a j * eqT a' j) by grind, S_mul]
  refine S_congr fun i hi => ?_
  have hm : (c * 2 ^ a.length + i) % 2 ^ a.length = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hd : (c * 2 ^ a.length + i) / 2 ^ a.length = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hi, Nat.zero_add]
  rw [eqT_append, eqT_append, ← hl, hm, hd]
  grind

/-- `v` at bit `i` of `z`, or `v + 1`. -/
def pl (v : F) (i z : Nat) : F := if z.testBit i then v else v + 1

/-- **The top claim's weight on the 1,600 places** is what lane 31 of the rows adds up (`KeccakRowsSound.ends31_spec`):
the three dyadic blocks `[0, 1024)`, `[1024, 1536)`, `[1536, 1600)`. -/
theorem weight_eq (r x : Nat → F) :
    (Row.top (eqA [r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9, r 10])).dot
        (look (eqA [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10])) =
      (([(0, 10), (1024, 9), (1536, 6)] : List (Nat × Nat)).map fun bf =>
        ((List.range bf.2).map fun i => 1 + r i + x i).foldl (· * ·) 1 *
        (((List.range 11).drop bf.2).map fun i => pl (r i) i bf.1 * pl (x i) i bf.1).foldl (· * ·) 1).foldl (· + ·) 0 := by
  have past : ∀ i, i < 448 → (if 1600 + i < 1600 then CommRingOps.mul (look (eqA [r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7,
      r 8, r 9, r 10]) (1600 + i)) (look (eqA [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10]) (1600 + i))
      else CommRingOps.zero) = CommRingOps.zero := fun i _ => if_neg (by omega)
  simp only [Row.dot]
  rw [show (2 ^ 11 : Nat) = 1600 + 448 from rfl, sumTo_split, sumTo_eq_zero 448 past, h.add, h.zero, sumTo_S h,
    show ∀ y : F, y + 0 = y from fun y => by grind]
  rw [S_congr (g := fun j => eqT [r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9, r 10] j *
      eqT [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10] j) fun j hj => by
    rw [if_pos hj, look_eqA, look_eqA, h.mul, eqTab_eqT h _ _ (by simp; omega), eqTab_eqT h _ _ (by simp; omega)]]
  rw [show 1600 = 1024 + (512 + 64) from rfl, S_split, S_split]
  have b1 := block_sum h [r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9] [r 10]
    [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9] [x 10] 0 rfl
  have b2 := block_sum h [r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8] [r 9, r 10]
    [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8] [x 9, x 10] 2 rfl
  have b3 := block_sum h [r 0, r 1, r 2, r 3, r 4, r 5] [r 6, r 7, r 8, r 9, r 10]
    [x 0, x 1, x 2, x 3, x 4, x 5] [x 6, x 7, x 8, x 9, x 10] 24 rfl
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul, List.cons_append,
    List.nil_append, Nat.zero_add] at b1 b2 b3
  simp only [← Nat.add_assoc, Nat.reduceAdd]
  rw [b1, b2, b3]
  simp [pl, eqT, List.range_succ, List.foldl, List.foldr, Nat.testBit]
  simp only [show ∀ y : F, y + 1 = 1 + y from fun y => by grind]
  generalize 1 + r 0 + x 0 = a0
  generalize 1 + r 1 + x 1 = a1
  generalize 1 + r 2 + x 2 = a2
  generalize 1 + r 3 + x 3 = a3
  generalize 1 + r 4 + x 4 = a4
  generalize 1 + r 5 + x 5 = a5
  generalize 1 + r 6 + x 6 = a6
  generalize 1 + r 7 + x 7 = a7
  generalize 1 + r 8 + x 8 = a8
  generalize 1 + r 9 + x 9 = a9
  generalize 1 + r 6 = b6
  generalize 1 + x 6 = c6
  generalize 1 + r 7 = b7
  generalize 1 + x 7 = c7
  generalize 1 + r 8 = b8
  generalize 1 + x 8 = c8
  generalize 1 + r 9 = b9
  generalize 1 + x 9 = c9
  generalize 1 + r 10 = b10
  generalize 1 + x 10 = c10
  grind

#assert_std_axioms agree_bin320 rho_eq eqTab_eqT eqTab_kn lane_sum side_gen side_sum reindex dot_eq piInv bit_single delta_sum lane_delta moved_reads wnext_eq rc_dot pw_eq placeW_eq
  evalCoeffs_eq S_swap proj_eq eqT_bits top_rc
  mle_congr halve_mle S_split S_even_odd eqT_dot block_sum
  weight_eq

end Dsig.Sheetpan.KeccakRowsLayer
