-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.Core

/-!
# A share that its seat's key proves

`AccountableLiveness` audits the seats whose valid share of an opening is not on record, and takes a `Rule` with a key for each seat and a test `validShare` of a share against it. For a ticket the
test is the seat's column. For a batch of the flow curve there was none: a share `d = <S, U> + pad` was counted when its seat had signed it, and any numbers can be signed. Here is the test
(`panzk-zkvm`, `solana_squared::flow_share_proof`), over any field.

Whoever deals the key writes, for each seat and each batch of a window, rows of numbers: the seat's share `S` of the key, its pad of that batch, and blinds. A row is a polynomial's values at the
roots of one, and the polynomial has more coefficients, drawn at random. The rows are written out at other places, and the root over those is in the seat's key. That `d` is the share is a list
of sums of products of the rows' numbers with numbers that everybody has. A proof shows, for a combination of those sums that is drawn from the share, one polynomial `shown`, and the rows at
places that are drawn from `shown`. Whoever checks it sums `shown` at the roots, and compares it at each place with the rows there.

* `the_rows_polynomial_passes`: for the polynomial that the rows make, every place agrees, and its values at the roots sum to what the rows' products sum to when the blind sums to nothing.
  So a seat that shows its share passes, and `honest_responder_never_leaked` is about it.
* `shown_is_the_rows_or_few_places_agree`, `a_wrong_sum_is_found`: a `shown` that sums to something else at the roots is another polynomial than the rows', and agrees with it at fewer of
  the places than it has coefficients. The rows under a key are the dealer's, so each place that a proof opens finds it but for `coefficients / places` of the draws.
* `one_weight_hides`: a share that differs from the rows' in one number passes a combination for one value of that number's weight and no other: one draw in the field.

The draws are of a hash of what they follow, as elsewhere. What is not stated here: that the rows under a key are of their degree, which whoever deals the key is trusted for, as for the shares.
-/

namespace PanZk.Zkvm.FlowShareCheck

set_option autoImplicit false

open Dsig.Piop
open CommRingOps

variable {R : Type}

/-- The sum of `f` over the points `l`. -/
def total [CommRingOps R] (f : R → R) : List R → R
  | [] => zero
  | x :: xs => add (f x) (total f xs)

theorem total_congr [CommRingOps R] {f g : R → R} : ∀ {l : List R}, (∀ x ∈ l, f x = g x) → total f l = total g l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [total]
    rw [h x List.mem_cons_self, total_congr fun y m => h y (List.mem_cons_of_mem x m)]

theorem total_add [LawfulCommRing R] (f g : R → R) : ∀ l : List R, total (fun x => add (f x) (g x)) l = add (total f l) (total g l)
  | [] => (LawfulCommRing.add_zero zero).symm
  | x :: xs => by
    simp only [total]
    rw [total_add f g xs, LawfulCommRing.add_add_add_comm]

/-- What the rows make for one combination: each row times its line, and the blind. -/
def rowsPoly [CommRingOps R] (blind : UniPoly R) : List (UniPoly R × UniPoly R) → UniPoly R
  | [] => blind
  | (row, line) :: rest => (row.mul line).add (rowsPoly blind rest)

/-- The same of the rows' values at one point. -/
def rowsAt [CommRingOps R] (blind : UniPoly R) (rows : List (UniPoly R × UniPoly R)) (x : R) : R :=
  rows.foldr (fun rl acc => add (mul (rl.1.eval x) (rl.2.eval x)) acc) (blind.eval x)

/-- The products alone, without the blind. -/
def products [CommRingOps R] (rows : List (UniPoly R × UniPoly R)) (x : R) : R :=
  rows.foldr (fun rl acc => add (mul (rl.1.eval x) (rl.2.eval x)) acc) zero

theorem rowsPoly_eval [LawfulCommRing R] (blind : UniPoly R) (x : R) : ∀ rows : List (UniPoly R × UniPoly R), (rowsPoly blind rows).eval x = rowsAt blind rows x
  | [] => rfl
  | (row, line) :: rest => by
    simp only [rowsPoly, rowsAt, List.foldr_cons]
    rw [UniPoly.eval_add, UniPoly.eval_mul, rowsPoly_eval blind x rest]
    rfl

theorem rowsAt_eq [LawfulCommRing R] (blind : UniPoly R) (x : R) : ∀ rows : List (UniPoly R × UniPoly R), rowsAt blind rows x = add (products rows x) (blind.eval x)
  | [] => (LawfulCommRing.zero_add _).symm
  | (row, line) :: rest => by
    have ih := rowsAt_eq blind x rest
    simp only [rowsAt, products, List.foldr_cons] at ih ⊢
    rw [ih, LawfulCommRing.add_assoc]

/-- **The polynomial that the rows make passes.** It is the rows' sum at every place, and where the blind's values at the roots sum to nothing, its values there sum to what the products do:
the number that the share gives. -/
theorem the_rows_polynomial_passes [LawfulCommRing R] (blind : UniPoly R) (rows : List (UniPoly R × UniPoly R)) (roots : List R) (nothing : total blind.eval roots = zero) :
    (∀ x, (rowsPoly blind rows).eval x = rowsAt blind rows x) ∧ total (rowsPoly blind rows).eval roots = total (products rows) roots := by
  refine ⟨fun x => rowsPoly_eval blind x rows, ?_⟩
  rw [total_congr (g := fun x => add (products rows x) (blind.eval x)) fun x _ => (rowsPoly_eval blind x rows).trans (rowsAt_eq blind x rows)]
  rw [total_add, nothing, LawfulCommRing.add_zero]

/-- **What a proof shows is the rows' polynomial, or agrees with it at few places**: at no more of any places than the two have coefficients, less one. -/
theorem shown_is_the_rows_or_few_places_agree [LawfulIntegralDomain R] [DecidableEq R] (d : Nat) (shown rows : UniPoly R) (places : List R) (apart : places.Nodup)
    (hs : shown.coeffs.length ≤ d + 1) (hr : rows.coeffs.length ≤ d + 1) :
    (∀ x, shown.eval x = rows.eval x) ∨ (places.filter fun x => decide (shown.eval x = rows.eval x)).length ≤ d := by
  have same : ∀ x, (shown.eval x = rows.eval x) ↔ (shown.sub rows).eval x = zero := fun x => by
    rw [UniPoly.eval_sub]
    exact (LawfulIntegralDomain.sub_eq_zero_iff _ _).symm
  have len : (shown.sub rows).coeffs.length ≤ d + 1 := by
    have := UniPoly.subCoeffs_length_le shown.coeffs rows.coeffs
    simp only [UniPoly.sub]
    omega
  cases all : (shown.sub rows).coeffs.all (fun c => decide (c = zero)) with
  | true =>
    refine .inl fun x => (same x).2 ?_
    exact UniPoly.evalCoeffs_eq_zero_of_all_zero x _ fun c m => of_decide_eq_true (List.all_eq_true.mp all c m)
  | false =>
    refine .inr ?_
    have some : ∃ c ∈ (shown.sub rows).coeffs, c ≠ zero := by
      rcases List.all_eq_false.mp all with ⟨c, m, h⟩
      exact ⟨c, m, fun e => h (decide_eq_true e)⟩
    have few := schwartzZippel_roots_le_deg d (shown.sub rows) places apart len some
    rw [List.filter_congr (q := fun x => decide ((shown.sub rows).eval x = zero)) fun x _ => decide_eq_decide.2 (same x)]
    exact few

/-- **A wrong sum is found.** What is shown sums at the roots to something else than the rows' polynomial does. Then, of any places, the two agree at fewer than they have coefficients. -/
theorem a_wrong_sum_is_found [LawfulIntegralDomain R] [DecidableEq R] (d : Nat) (shown rows : UniPoly R) (roots places : List R) (apart : places.Nodup)
    (hs : shown.coeffs.length ≤ d + 1) (hr : rows.coeffs.length ≤ d + 1) (wrong : total shown.eval roots ≠ total rows.eval roots) :
    (places.filter fun x => decide (shown.eval x = rows.eval x)).length ≤ d :=
  (shown_is_the_rows_or_few_places_agree d shown rows places apart hs hr).resolve_left fun same => wrong (total_congr fun x _ => same x)

/-- **One draw in the field hides a difference.** A share differs from the rows' by `δ` in one number, and `rest` is what the other weights make of the others. The combination comes to
nothing for one weight of that number and no other. -/
theorem one_weight_hides [LawfulIntegralDomain R] {δ rest w w' : R} (differs : δ ≠ zero) (h : add (mul w δ) rest = zero) (h' : add (mul w' δ) rest = zero) : w = w' :=
  LawfulIntegralDomain.mul_right_cancel differs (LawfulCommRing.add_right_cancel (h.trans h'.symm))

/-- Over the 61-bit field of `Dsig.Piop`: a polynomial of 584 coefficients that is not the rows' agrees with it at 583 of 2,048 places at the most. -/
theorem at_these_sizes (shown rows : UniPoly Fp61) (places : List Fp61) (apart : places.Nodup) (hs : shown.coeffs.length ≤ 584) (hr : rows.coeffs.length ≤ 584)
    (differ : ∃ x, shown.eval x ≠ rows.eval x) : (places.filter fun x => decide (shown.eval x = rows.eval x)).length ≤ 583 :=
  (shown_is_the_rows_or_few_places_agree 583 shown rows places apart hs hr).resolve_left fun same => differ.elim fun x ne => ne (same x)

end PanZk.Zkvm.FlowShareCheck
