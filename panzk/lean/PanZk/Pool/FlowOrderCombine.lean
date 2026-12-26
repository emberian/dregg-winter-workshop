-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowCurve
import Dsig.Spine.PrimeField
import Dsig.Piop.TwistSharedAlg
import Dsig.Tactics.FieldAlg

/-!
# Random combinations of linear equations over the primes of a flow curve

The coefficients of a ciphertext are linear equations in the short words of its encryption and the lots of its order (`Row`). `PanZk.Pool.FlowOrderAdmission`
checks combinations of them. Fix the short words and the order. If one equation fails modulo `q`, a combination of all of them with
coefficients drawn from `S` holds for at most a `1/|S|` part of the draws (`combine_count`), and two draws both hold for at most a `1/|S|²` part
(`combine_twice_count`): with all residues, below `2^-121`.

**What is assumed when this is used.** The draw comes after the words and the order are fixed: it is a hash of the digest that fixes them, the note, the
key and the ciphertext, and that such a hash is a fresh draw for each new input is the random-oracle assumption, stated here by nothing.
-/

namespace PanZk.Pool.FlowOrderCombine

open Dsig.Piop Dsig.Piop.Twist Dsig.Spine.PrimeField CommRingOps LawfulCommRing
open PanZk.Pool.FlowCurve (q0 q1)

set_option autoImplicit false

/-! ## The primes -/

/-- `q0 - 1 = 2^54 · 127`. -/
def q0Cert : Dsig.Sidecar.Prime.Cert := ⟨q0, [.trial 2, .pock q0 3 [(2, 54)]]⟩
/-- `q1 - 1 = 2^13 · 1019 · 4871 · 56708411`; the first three pass the root. -/
def q1Cert : Dsig.Sidecar.Prime.Cert := ⟨q1, [.trial 2, .trial 1019, .trial 4871, .pock q1 3 [(2, 13), (1019, 1), (4871, 1)]]⟩

theorem q0_prime : Dsig.Sidecar.Prime.IsPrime q0 := Dsig.Sidecar.Prime.check_sound (c := q0Cert) (by decide +kernel)
theorem q1_prime : Dsig.Sidecar.Prime.IsPrime q1 := Dsig.Sidecar.Prime.check_sound (c := q1Cert) (by decide +kernel)

instance : PrimeModulus q0 := ⟨q0_prime⟩
instance : PrimeModulus q1 := ⟨q1_prime⟩

/-! ## Equations -/

/-- An equation: the coefficient of each short word, that of a lot at each place of the schedule, and the right side. -/
structure Row where
  coef : Nat → Nat
  lot : Nat → Nat
  side : Nat

/-- `Σ xs_i f(i)`. -/
def weigh : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | x :: l, f => x * f 0 + weigh l fun i => f (i + 1)

def Row.left (r : Row) (xs : List Nat) (at_ qty : Nat) : Nat := weigh xs r.coef + r.lot at_ * qty
def Row.Holds (q : Nat) (r : Row) (xs : List Nat) (at_ qty : Nat) : Prop := r.left xs at_ qty % q = r.side % q

/-- The combination of the equations with these coefficients. -/
def combine : List Nat → List Row → Row
  | g :: gs, r :: rs =>
    let c := combine gs rs
    ⟨fun i => g * r.coef i + c.coef i, fun i => g * r.lot i + c.lot i, g * r.side + c.side⟩
  | _, _ => ⟨fun _ => 0, fun _ => 0, 0⟩

theorem weigh_zero : ∀ xs : List Nat, weigh xs (fun _ => 0) = 0
  | [] => rfl
  | x :: l => by simp [weigh, weigh_zero l]

theorem weigh_linear (g : Nat) : ∀ (xs : List Nat) (f h : Nat → Nat), weigh xs (fun i => g * f i + h i) = g * weigh xs f + weigh xs h
  | [], _, _ => by simp [weigh]
  | x :: l, f, h => by
    simp only [weigh, weigh_linear g l, Nat.mul_add, Nat.mul_left_comm x g]
    omega

theorem combine_left (g : Nat) (gs : List Nat) (r : Row) (rs : List Row) (xs : List Nat) (at_ qty : Nat) :
    (combine (g :: gs) (r :: rs)).left xs at_ qty = g * r.left xs at_ qty + (combine gs rs).left xs at_ qty := by
  simp only [Row.left, combine, weigh_linear, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

/-! ## Counting -/

theorem off_step {R : Type} [LawfulCommRing R] (g x y u v : R) :
    add (mul g (sub x y)) (sub u v) = sub (add (mul g x) u) (add (mul g y) v) := by field_alg

section Count

variable {q : Nat} [PrimeModulus q]

/-- What an equation is off by. -/
def Row.off (r : Row) (xs : List Nat) (at_ qty : Nat) : PField q :=
  sub (PField.ofNat (r.left xs at_ qty)) (PField.ofNat r.side)

theorem sub_eq_zero {a b : PField q} : sub a b = zero ↔ a = b := by
  rw [sub_eq_add_neg]
  refine ⟨fun h => ?_, fun h => by rw [h, add_comm, add_left_neg]⟩
  have := congrArg (fun x => add x b) h
  simpa only [add_assoc, add_left_neg, add_zero, zero_add] using this

theorem Row.off_eq_zero {r : Row} {xs : List Nat} {at_ qty : Nat} : r.off (q := q) xs at_ qty = zero ↔ r.Holds q xs at_ qty :=
  sub_eq_zero.trans (PField.ofNat_eq_iff _ _)

theorem ofNat_val_self (g : PField q) : PField.ofNat g.val = g := PField.ext (PField.val_of_lt g)

/-- What a combination is off by is that combination of what the equations are off by. -/
theorem linComb_off (xs : List Nat) (at_ qty : Nat) : ∀ (rs : List Row) (gs : List (PField q)) (a : PField q), gs.length = rs.length →
    linComb a (rs.map fun r => r.off xs at_ qty) gs = add a ((combine (gs.map PField.val) rs).off xs at_ qty)
  | [], [], a, _ => by
    have z : (combine ([] : List Nat) []).off (q := q) xs at_ qty = zero :=
      Row.off_eq_zero.2 (by simp [Row.Holds, Row.left, combine, weigh_zero])
    show a = add a _
    rw [List.map_nil, z, add_zero]
  | r :: rs, g :: gs, a, h => by
    show linComb (add a (mul g (r.off xs at_ qty))) (rs.map fun r => r.off xs at_ qty) gs = _
    rw [linComb_off xs at_ qty rs gs _ (Nat.succ.inj h), add_assoc]
    congr 1
    simp only [Row.off, List.map_cons, combine_left]
    show _ = sub (PField.ofNat _) (PField.ofNat (g.val * r.side + (combine (gs.map PField.val) rs).side))
    rw [PField.ofNat_add, PField.ofNat_mul, PField.ofNat_add, PField.ofNat_mul, ofNat_val_self]
    exact off_step _ _ _ _ _

omit [PrimeModulus q] in
theorem tuples_length_eq (S : List (PField q)) : ∀ (n : Nat) (gs : List (PField q)), gs ∈ tuples S n → gs.length = n
  | 0, gs, h => by simp [tuples] at h; simp [h]
  | n + 1, gs, h => by
    simp only [tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, t, ht, rfl⟩ := h
    simp [tuples_length_eq S n t ht]

/-- The draws whose combination holds. -/
def passing (S : List (PField q)) (rs : List Row) (xs : List Nat) (at_ qty : Nat) : List (List (PField q)) :=
  (tuples S rs.length).filter fun gs => decide ((combine (gs.map PField.val) rs).off (q := q) xs at_ qty = zero)

theorem mem_passing {S : List (PField q)} {rs : List Row} {xs : List Nat} {at_ qty : Nat} {gs : List (PField q)} :
    gs ∈ passing S rs xs at_ qty ↔ gs ∈ tuples S rs.length ∧ (combine (gs.map PField.val) rs).Holds q xs at_ qty := by
  simp only [passing, List.mem_filter, decide_eq_true_eq, Row.off_eq_zero]

/-- **If one equation fails, few draws hide it**: at most a `1/|S|` part of them. -/
theorem combine_count (S : List (PField q)) (hS : S.Nodup) (rs : List Row) (xs : List Nat) (at_ qty : Nat)
    (bad : ∃ r ∈ rs, ¬ r.Holds q xs at_ qty) : (passing S rs xs at_ qty).length * S.length ≤ S.length ^ rs.length := by
  obtain ⟨r, hr, hb⟩ := bad
  have h := Shared.affine_zero_count S hS (rs.map fun r => r.off xs at_ qty) zero
    ⟨_, List.mem_map.2 ⟨r, hr, rfl⟩, fun e => hb (Row.off_eq_zero.1 e)⟩
  rw [List.length_map] at h
  have same : passing S rs xs at_ qty =
      (tuples S rs.length).filter fun gs => decide (linComb zero (rs.map fun r => r.off xs at_ qty) gs = zero) :=
    List.filter_congr fun gs m => by rw [linComb_off xs at_ qty rs gs zero (tuples_length_eq S _ gs m), zero_add]
  rw [same]
  exact h

/-- **Two draws**: both hide a failed equation for at most a `1/|S|²` part of the pairs. -/
theorem combine_twice_count (S : List (PField q)) (hS : S.Nodup) (rs : List Row) (xs : List Nat) (at_ qty : Nat)
    (bad : ∃ r ∈ rs, ¬ r.Holds q xs at_ qty) :
    ((passing S rs xs at_ qty).flatMap fun a => (passing S rs xs at_ qty).map fun b => (a, b)).length * (S.length * S.length) ≤
      S.length ^ rs.length * S.length ^ rs.length := by
  have h := combine_count S hS rs xs at_ qty bad
  have pairs : ∀ l m : List (List (PField q)), (l.flatMap fun a => m.map fun b => (a, b)).length = l.length * m.length := by
    intro l m
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]; omega
  rw [pairs, Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul h h

end Count

/-- Two draws of all residues modulo either prime hide a failure with probability below `2^-121`. -/
theorem two_draws_suffice : 2 ^ 121 < q0 * q0 ∧ 2 ^ 121 < q1 * q1 := by decide

end PanZk.Pool.FlowOrderCombine

#assert_std_axioms
  PanZk.Pool.FlowOrderCombine.q0_prime
  PanZk.Pool.FlowOrderCombine.q1_prime
  PanZk.Pool.FlowOrderCombine.mem_passing
  PanZk.Pool.FlowOrderCombine.combine_count
  PanZk.Pool.FlowOrderCombine.combine_twice_count
