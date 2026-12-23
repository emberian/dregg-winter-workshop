-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningWeight
import Dsig.Spine.BinPcsVerifyEval

/-!
# The points of an opening's code, by the place's bits and by the fold's map

A query of an opening folds fibers of the code at points of `GF(2^64)`: `BinPcsVerify.twiddle tws step j` and `point tws (step + 1) j`, read from the
table `tws = twBases d steps` of each step's offset and basis. Two facts let a verifier's steps reach them with few products:

* `twiddle_add`, `point_add`: a point is affine in the index's bits, so the points of a fiber differ from the first one's by constants;
* `point_succ`: the point one step on is `g (x^2 + x)` of the point `x` before, `g` a constant of the step (`gNext`). It holds where the first
  basis element of each step maps to a unit (`TwReg`, a condition on the table alone).

`BaseEmb` is what the embedding of `GF(2^64)` in a challenge field is used for here: it preserves products and one.
-/

namespace PanZk.Zkvm.TransparentOpeningPoints

open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerify (Subspaces twBasesGo twBasesOnCoset twBases twiddle point xPow)

set_option autoImplicit false

abbrev G := GF2_64

/-! ## The base field in a challenge field -/

/-- The embedding of `GF(2^64)` in the challenge field preserves products, one and zero. -/
class BaseEmb (F : ChallengeField) : Prop where
  mul : ∀ a b : G, (ofLimb0 (CommRingOps.mul a b) : F.E) = ofLimb0 a * ofLimb0 b
  one : (ofLimb0 (CommRingOps.one : G) : F.E) = 1
  zero : (ofLimb0 (CommRingOps.zero : G) : F.E) = 0

theorem psmul_eq_map (c : G) : ∀ l : List G, psmul c l = l.map (CommRingOps.mul c)
  | [] => rfl
  | a :: l => by rw [psmul, psmul_eq_map c l]; rfl

theorem modg_C192 (c : G) : modg mK192.low [c] = [c, CommRingOps.zero, CommRingOps.zero] := by
  show addHead c (mulXmod mK192.low (List.replicate 3 CommRingOps.zero)) = _
  have h : mulXmod mK192.low (List.replicate 3 (CommRingOps.zero : G)) = List.replicate 3 CommRingOps.zero := by decide
  rw [h]
  show [CommRingOps.add c CommRingOps.zero, CommRingOps.zero, CommRingOps.zero] = _
  rw [LawfulCommRing.add_zero]

theorem ofLimb0_mul_left192 (c : G) (a : K192) : (CommRingOps.mul (ofLimb0 c) a).1 = a.1.map (CommRingOps.mul c) := by
  rw [show (ofLimb0 c : K192) = red mK192 (Pol.C c) from K.ext (modg_C192 c).symm, K.C_mul]
  exact psmul_eq_map c a.1

instance : BaseEmb bin192 where
  mul a b := by
    apply K.ext
    show _ = (CommRingOps.mul (ofLimb0 a) (ofLimb0 b : K192)).1
    rw [ofLimb0_mul_left192]
    show [CommRingOps.mul a b, CommRingOps.zero, CommRingOps.zero] =
      [CommRingOps.mul a b, CommRingOps.mul a CommRingOps.zero, CommRingOps.mul a CommRingOps.zero]
    rw [LawfulCommRing.mul_zero]
  one := by decide
  zero := rfl

instance : BaseEmb bin320 where
  mul a b := Dsig.Spine.BinPcsVerifyEval.ofLimb0_mul a b
  one := Dsig.Spine.BinPcsVerifyEval.ofLimb0_one
  zero := rfl

variable {F : ChallengeField}

theorem emb_add (a b : G) : (ofLimb0 (CommRingOps.add a b) : F.E) = ofLimb0 a + ofLimb0 b := Dsig.Spine.ofLimb0_add' a b

/-! ## The table of a code's steps -/

/-- `x^2 + x`. -/
def sqAdd (x : G) : G := CommRingOps.add (CommRingOps.mul x x) x

theorem add_self (a : G) : CommRingOps.add a a = CommRingOps.zero := GF2_64.ext (Nat.xor_self _)

theorem sqAdd_add (a b : G) : sqAdd (CommRingOps.add a b) = CommRingOps.add (sqAdd a) (sqAdd b) := by
  unfold sqAdd
  have h := add_self (CommRingOps.mul a b)
  have e : CommRingOps.add (CommRingOps.mul (CommRingOps.add a b) (CommRingOps.add a b)) (CommRingOps.add a b) =
      CommRingOps.add (CommRingOps.add (CommRingOps.add (CommRingOps.mul a a) a) (CommRingOps.add (CommRingOps.mul b b) b))
        (CommRingOps.add (CommRingOps.mul a b) (CommRingOps.mul a b)) := by field_alg
  rw [e, h, LawfulCommRing.add_zero]

theorem sqAdd_zero : sqAdd CommRingOps.zero = CommRingOps.zero := by decide

theorem sqAdd_one : sqAdd CommRingOps.one = CommRingOps.zero := by decide

/-- The entry of step `t`: its offset and its basis. -/
def entry (tws : Subspaces) (t : Nat) : G × List G := tws.getD t (CommRingOps.zero, [])

/-- The constant of the map from step `t` to step `t + 1`: the inverse of the image of step `t`'s first basis element. -/
def gNext (tws : Subspaces) (t : Nat) : G := GF2_64.inv (sqAdd ((entry tws t).2.headD CommRingOps.zero))

/-- The entry after `(o, tw)`. -/
def stepOf (p : G × List G) : G × List G :=
  let g := GF2_64.inv ((p.2.map sqAdd).headD CommRingOps.zero)
  (CommRingOps.mul (sqAdd p.1) g, (p.2.map sqAdd).tail.map fun b => CommRingOps.mul b g)

theorem headD_map_sqAdd : ∀ tw : List G, (tw.map sqAdd).headD CommRingOps.zero = sqAdd (tw.headD CommRingOps.zero)
  | [] => sqAdd_zero.symm
  | _ :: _ => rfl

theorem tail_map_sqAdd : ∀ tw : List G, (tw.map sqAdd).tail = tw.tail.map sqAdd
  | [] => rfl
  | _ :: _ => rfl

theorem stepOf_eq (p : G × List G) : stepOf p =
    (CommRingOps.mul (sqAdd p.1) (GF2_64.inv (sqAdd (p.2.headD CommRingOps.zero))),
      (p.2.tail.map sqAdd).map fun b => CommRingOps.mul b (GF2_64.inv (sqAdd (p.2.headD CommRingOps.zero)))) := by
  unfold stepOf
  rw [headD_map_sqAdd, tail_map_sqAdd]

theorem twBasesGo_succ (n : Nat) (basis : List G) (shift : G) :
    twBasesGo (n + 1) basis shift =
      (CommRingOps.mul shift (GF2_64.inv (basis.headD CommRingOps.zero)),
        basis.tail.map fun b => CommRingOps.mul b (GF2_64.inv (basis.headD CommRingOps.zero))) ::
      twBasesGo n ((basis.tail.map fun b => CommRingOps.mul b (GF2_64.inv (basis.headD CommRingOps.zero))).map
        fun w => CommRingOps.add (CommRingOps.mul w w) w)
        (CommRingOps.add (CommRingOps.mul (CommRingOps.mul shift (GF2_64.inv (basis.headD CommRingOps.zero)))
          (CommRingOps.mul shift (GF2_64.inv (basis.headD CommRingOps.zero))))
          (CommRingOps.mul shift (GF2_64.inv (basis.headD CommRingOps.zero)))) := rfl

/-- **Each entry of the table is the step of the one before.** -/
theorem twBasesGo_step : ∀ (n : Nat) (basis : List G) (shift : G) (t : Nat), t + 1 < n →
    (twBasesGo n basis shift).getD (t + 1) (CommRingOps.zero, []) = stepOf ((twBasesGo n basis shift).getD t (CommRingOps.zero, []))
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | 1, _, _, _, h => absurd h (by omega)
  | n + 2, basis, shift, 0, _ => by
    rw [twBasesGo_succ (n + 1), twBasesGo_succ n]
    rfl
  | n + 2, basis, shift, t + 1, h => by
    rw [twBasesGo_succ (n + 1)]
    exact twBasesGo_step (n + 1) _ _ t (by omega)

theorem entry_succ (d steps t : Nat) (h : t + 1 < steps) : entry (twBases d steps) (t + 1) = stepOf (entry (twBases d steps) t) := by
  unfold entry twBases twBasesOnCoset
  rw [Dsig.Spine.BinPcsVerifyEval.toArray_getD, Dsig.Spine.BinPcsVerifyEval.toArray_getD]
  exact twBasesGo_step steps _ _ t h

/-! ## A point is affine in the index's bits -/

/-- The sum of the basis elements `tw_i` at the set bits `k + i` of `j`. -/
def twBits : List G → Nat → Nat → G
  | [], _, _ => CommRingOps.zero
  | t :: ts, k, j => CommRingOps.add (if j.testBit k then t else CommRingOps.zero) (twBits ts (k + 1) j)

theorem foldl_twBits (j : Nat) : ∀ (tw : List G) (k : Nat) (acc : G),
    (tw.zipIdx k).foldl (fun acc (p : G × Nat) => if j.testBit p.2 then CommRingOps.add acc p.1 else acc) acc =
      CommRingOps.add acc (twBits tw k j)
  | [], _, acc => by
    show acc = CommRingOps.add acc CommRingOps.zero
    rw [LawfulCommRing.add_zero]
  | t :: ts, k, acc => by
    rw [List.zipIdx_cons, List.foldl_cons, foldl_twBits j ts (k + 1), twBits]
    by_cases hb : j.testBit k
    · simp only [hb, ite_true]; rw [LawfulCommRing.add_assoc]
    · simp only [hb, Bool.false_eq_true, ite_false]; rw [LawfulCommRing.zero_add]

/-- `twiddle` is the offset plus the basis elements at the index's set bits. -/
theorem twiddle_eq (tws : Subspaces) (t j : Nat) :
    twiddle tws t j = CommRingOps.add (entry tws t).1 (twBits (entry tws t).2 0 j) := by
  unfold twiddle entry
  exact foldl_twBits j _ 0 _

theorem twBits_add_disjoint (a u : Nat) (h : ∀ i, (a + u).testBit i = (a.testBit i ^^ u.testBit i)) : ∀ (tw : List G) (k : Nat),
    twBits tw k (a + u) = CommRingOps.add (twBits tw k a) (twBits tw k u)
  | [], _ => by show CommRingOps.zero = CommRingOps.add CommRingOps.zero CommRingOps.zero; rw [LawfulCommRing.add_zero]
  | t :: ts, k => by
    rw [twBits, twBits, twBits, twBits_add_disjoint a u h ts (k + 1), h k]
    cases a.testBit k <;> cases u.testBit k <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, ite_true,
      Bool.false_eq_true, ite_false]
    · rw [LawfulCommRing.zero_add, LawfulCommRing.zero_add, LawfulCommRing.zero_add]
    · field_alg
    · field_alg
    · rw [LawfulCommRing.zero_add]
      generalize twBits ts (k + 1) a = x
      generalize twBits ts (k + 1) u = y
      have e : CommRingOps.add (CommRingOps.add t x) (CommRingOps.add t y) = CommRingOps.add (CommRingOps.add t t) (CommRingOps.add x y) := by
        field_alg
      rw [e, add_self, LawfulCommRing.zero_add]

/-- The bits of `2^m a + u` for `u < 2^m` are those of `2^m a` or those of `u`. -/
theorem testBit_shift_add (m a u : Nat) (hu : u < 2 ^ m) (i : Nat) :
    (2 ^ m * a + u).testBit i = ((2 ^ m * a).testBit i ^^ u.testBit i) := by
  rw [Nat.testBit_two_pow_mul_add a hu, show 2 ^ m * a = 2 ^ m * a + 0 from rfl, Nat.testBit_two_pow_mul_add a (Nat.two_pow_pos m)]
  by_cases hi : i < m
  · simp [hi]
  · simp only [hi, ite_false]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi))), Bool.xor_false]

/-- What index `u` adds to a point of step `t`, whatever the index it is added to. -/
def twOff (tws : Subspaces) (t u : Nat) : G := twBits (entry tws t).2 0 u

/-- **`twiddle` at `2^m a + u`** is `twiddle` at `2^m a` plus what `u` adds. -/
theorem twiddle_add (tws : Subspaces) (t m a u : Nat) (hu : u < 2 ^ m) :
    twiddle tws t (2 ^ m * a + u) = CommRingOps.add (twiddle tws t (2 ^ m * a)) (twOff tws t u) := by
  rw [twiddle_eq, twiddle_eq, twBits_add_disjoint _ _ (testBit_shift_add m a u hu), twOff, LawfulCommRing.add_assoc]

/-! ## The point one step on -/

theorem twBits_half : ∀ (tw : List G) (k j : Nat), twBits tw (k + 1) j = twBits tw k (j / 2)
  | [], _, _ => rfl
  | t :: ts, k, j => by rw [twBits, twBits, twBits_half ts (k + 1) j, Nat.testBit_succ]

/-- The image of a sum of basis elements, scaled: the sum of the next basis. -/
theorem twBits_map (g : G) : ∀ (tw : List G) (k j : Nat),
    twBits ((tw.map sqAdd).map fun b => CommRingOps.mul b g) k j = CommRingOps.mul (sqAdd (twBits tw k j)) g
  | [], _, _ => by
    show CommRingOps.zero = CommRingOps.mul (sqAdd CommRingOps.zero) g
    rw [sqAdd_zero, LawfulCommRing.zero_mul]
  | t :: ts, k, j => by
    rw [List.map_cons, List.map_cons, twBits, twBits, twBits_map g ts (k + 1) j, sqAdd_add, LawfulCommRing.right_distrib]
    by_cases hb : j.testBit k
    · simp only [hb, ite_true]
    · simp only [hb, Bool.false_eq_true, ite_false]; rw [sqAdd_zero, LawfulCommRing.zero_mul]

/-- Every step's first basis element maps to a unit: the table is of a code whose steps halve it. -/
def TwReg (tws : Subspaces) (n : Nat) : Prop :=
  ∀ t, t < n → sqAdd ((entry tws t).2.headD CommRingOps.zero) ≠ CommRingOps.zero

instance (tws : Subspaces) (n : Nat) : Decidable (TwReg tws n) := by unfold TwReg; infer_instance

/-- **The point one step on**: `point (t + 1) j = g (x^2 + x)` for `x = twiddle t j`, `g = gNext t`. -/
theorem point_succ (d steps : Nat) (t j : Nat) (ht : t + 1 < steps) (hreg : TwReg (twBases d steps) (t + 1)) :
    point (twBases d steps) (t + 1) j =
      CommRingOps.mul (sqAdd (twiddle (twBases d steps) t j)) (gNext (twBases d steps) t) := by
  have hne := hreg t (Nat.lt_succ_self t)
  unfold point gNext
  rw [twiddle_eq, twiddle_eq, entry_succ d steps t ht, stepOf_eq]
  generalize entry (twBases d steps) t = e at hne ⊢
  obtain ⟨o, tw⟩ := e
  show CommRingOps.add (GF2_64.ofNat (j % 2)) (CommRingOps.add (CommRingOps.mul (sqAdd o) (GF2_64.inv (sqAdd (tw.headD CommRingOps.zero))))
    (twBits ((tw.tail.map sqAdd).map fun b => CommRingOps.mul b (GF2_64.inv (sqAdd (tw.headD CommRingOps.zero)))) 0 (j / 2))) =
    CommRingOps.mul (sqAdd (CommRingOps.add o (twBits tw 0 j))) (GF2_64.inv (sqAdd (tw.headD CommRingOps.zero)))
  rw [twBits_map, sqAdd_add, LawfulCommRing.right_distrib]
  have hinv : CommRingOps.mul (sqAdd (tw.headD CommRingOps.zero)) (GF2_64.inv (sqAdd (tw.headD CommRingOps.zero))) = CommRingOps.one :=
    LawfulField.mul_inv_cancel _ hne
  generalize GF2_64.inv (sqAdd (tw.headD CommRingOps.zero)) = g at hinv ⊢
  -- the first basis element's bit is the index's low bit
  have hsplit : sqAdd (twBits tw 0 j) = CommRingOps.add (if j % 2 = 1 then sqAdd (tw.headD CommRingOps.zero) else CommRingOps.zero)
      (sqAdd (twBits tw.tail 0 (j / 2))) := by
    cases tw with
    | nil =>
      show sqAdd CommRingOps.zero = CommRingOps.add (if j % 2 = 1 then sqAdd CommRingOps.zero else CommRingOps.zero) (sqAdd CommRingOps.zero)
      rw [sqAdd_zero]; split <;> rw [LawfulCommRing.add_zero]
    | cons t0 ts =>
      rw [twBits, sqAdd_add, List.tail_cons, List.headD_cons]
      have hj : twBits ts 1 j = twBits ts 0 (j / 2) := twBits_half ts 0 j
      rw [hj, Nat.testBit_zero]
      by_cases h1 : j % 2 = 1
      · simp only [h1, decide_true, ite_true]
      · simp only [h1, decide_false, Bool.false_eq_true, ite_false]; rw [sqAdd_zero]
  rw [hsplit, LawfulCommRing.right_distrib]
  have hlow : GF2_64.ofNat (j % 2) = CommRingOps.mul (if j % 2 = 1 then sqAdd (tw.headD CommRingOps.zero) else CommRingOps.zero) g := by
    by_cases h1 : j % 2 = 1
    · simp only [h1, ite_true]; rw [hinv]; rfl
    · have h0 : j % 2 = 0 := by omega
      simp only [h1, ite_false]; rw [h0, LawfulCommRing.zero_mul]; rfl
  rw [hlow]
  field_alg

#assert_std_axioms twBasesGo_step entry_succ twiddle_eq twiddle_add twBits_map point_succ

end PanZk.Zkvm.TransparentOpeningPoints
