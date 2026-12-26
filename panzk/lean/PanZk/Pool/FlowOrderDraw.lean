-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowOrderAdmission
import PanZk.Pool.FlowOrderCombine

/-!
# What the drawn equations of an admission say

`FlowOrderAdmission` takes its equations in limbs from whoever checks; `FlowOrderCombine` counts the draws by which a combination hides an equation
that fails. `Equation.Is` says that an equation in limbs is a given row modulo the prime, which the checker establishes by computing it, and
`AdmittedOf.passes` that an accepted admission puts the draw among those counted.
-/

namespace PanZk.Pool.FlowOrderDraw

open Dsig.Piop.Twist Dsig.Spine.PrimeField
open PanZk.Pool.SwapClear (Word)
open PanZk.Pool.FlowKeeperSettle
open PanZk.Pool.FlowOrderAdmission PanZk.Pool.FlowOrderCombine

set_option autoImplicit false

/-- The number that two limbs are. -/
def wide (lo hi : List Word) (i : Nat) : Nat := (lo.getD i 0#64).toNat + limb * (hi.getD i 0#64).toNat

/-- The equation in limbs is the row `r` modulo `q`, at `n` short words and the 256 places of a schedule. -/
structure Is (q : Nat) (e : Equation) (r : Row) (n : Nat) : Prop where
  coef : ∀ i, i < n → wide e.lo e.hi i % q = r.coef i % q
  lot : ∀ i, i < 256 → wide e.lotLo e.lotHi i % q = r.lot i % q
  side : e.right % q = r.side % q

theorem nats_getD (l : List Word) (i : Nat) : (nats l).getD i 0 = (l.getD i 0#64).toNat := by
  simp only [nats, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem dot_eq_weigh : ∀ xs m : List Nat, dot xs m = weigh xs fun i => m.getD i 0
  | [], _ => by simp [dot, weigh]
  | x :: l, [] => by
    have z : (fun i => ([] : List Nat).getD i 0) = fun _ => 0 := by funext i; simp
    rw [z, weigh_zero]; rfl
  | x :: l, b :: m => by
    show x * b + dot l m = _
    rw [dot_eq_weigh l m]; rfl

/-- The two inner products in limbs are one. -/
theorem limbs_weigh (xs : List Nat) (lo hi : List Word) : dot xs (nats lo) + limb * dot xs (nats hi) = weigh xs (wide lo hi) := by
  have e : wide lo hi = fun i => limb * (hi.getD i 0#64).toNat + (lo.getD i 0#64).toNat := by funext i; exact Nat.add_comm _ _
  rw [e, weigh_linear, dot_eq_weigh, dot_eq_weigh, Nat.add_comm]
  simp only [nats_getD]

theorem weigh_congr {q : Nat} : ∀ (xs : List Nat) (f g : Nat → Nat), (∀ i, i < xs.length → f i % q = g i % q) → weigh xs f % q = weigh xs g % q
  | [], _, _, _ => rfl
  | x :: l, f, g, h => by
    have h₀ := h 0 (Nat.succ_pos _)
    have h₁ := weigh_congr l (fun i => f (i + 1)) (fun i => g (i + 1)) fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
    simp only [weigh]
    rw [Nat.add_mod, Nat.mul_mod, h₀, h₁, ← Nat.mul_mod, ← Nat.add_mod]

theorem Is.holds {q : Nat} {e : Equation} {r : Row} {xs : List Nat} (h : Is q e r xs.length) {at_ qty : Nat} (ha : at_ < 256) :
    e.Holds q xs at_ qty ↔ r.Holds q xs at_ qty := by
  have left : e.left xs at_ qty % q = r.left xs at_ qty % q := by
    have a := weigh_congr xs _ _ h.coef
    have b := h.lot at_ ha
    show (dot xs (nats e.lo) + limb * dot xs (nats e.hi) + wide e.lotLo e.lotHi at_ * qty) % q = _
    rw [limbs_weigh, Row.left, Nat.add_mod, Nat.mul_mod, a, b, ← Nat.mul_mod, ← Nat.add_mod]
  unfold Equation.Holds Row.Holds
  rw [left, h.side]

/-- The short words that `cs` cuts from these blocks. -/
def short (cs : List Cut) (bs : List (List Word)) : List Nat := nats (cs.map (Cut.of bs.flatten))

theorem place_lt {o : Order} (h : o.tick.toNat < 128) : place o < 256 := by unfold place; split <;> omega

/-- **An accepted admission is a draw that passes.** Where an equation it was given is the combination of `rs` by `gs`, that draw is among those that
`combine_count` counts, for the order in the escrow and the short words that the digest fixes. So when an equation of `rs` fails for them, the draw was
one of at most a `1/|S|` part. (`Admitted` is the case of `cuts` and `blocks`.) -/
theorem AdmittedOf.passes {cs : List Cut} {n : Nat} {q : Nat} [PrimeModulus q] {m : Market} {l : Ladder} {cm feeCm digest : List Word} {eqs : List (Nat × Equation)} {o : Order}
    {bs : List (List Word)} (ok : AdmittedOf cs n m l cm feeCm digest eqs o bs) {e : Equation} (he : (q, e) ∈ eqs) {S : List (PField q)} {rs : List Row}
    {gs : List (PField q)} (hg : gs ∈ tuples S rs.length) (is : Is q e (combine (gs.map PField.val) rs) (short cs bs).length) :
    gs ∈ passing S rs (short cs bs) (place o) o.qty.toNat :=
  mem_passing.2 ⟨hg, (is.holds (place_lt ok.tick)).1 (ok.each _ he)⟩

end PanZk.Pool.FlowOrderDraw

#assert_std_axioms
  PanZk.Pool.FlowOrderDraw.Is.holds
  PanZk.Pool.FlowOrderDraw.AdmittedOf.passes
