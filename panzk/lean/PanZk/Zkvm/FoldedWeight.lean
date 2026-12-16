import PanZk.Zkvm.BinExtRecursion
import Dsig.Piop.TwistOneBit

/-! The terminal ring weight in Sheetpan's `wrap/sumcheck.rs`.
    The same 23 base columns advance by 20 Frobenius steps per lane.
    This checks the indexing and equations for arbitrary assignments,
    independently of the prover that fills them. -/
namespace PanZk.Zkvm.FoldedWeight

open Dsig.Piop.Twist Dsig.BinField PanZk.Zkvm.BinExtRecursion

abbrev E := BinExt320

/-- One coefficient times the first n equality factors. -/
def chain (c : E) (z r : Nat → E) : Nat → E
  | 0 => c
  | n + 1 => chain c z r n * (1 + z n + r n)

def dense (dim : Nat) (c z r : Nat → E) (i : Nat) : E :=
  chain (c i) (fun j => frob i (z j)) r dim

/-- Constraints on base, product and lane sum columns. The zero-length
    product is the coefficient copied into the same lane. -/
structure Rows (width lanes dim : Nat) (c z r : Nat → E)
    (base : Nat → Nat → E) (prod : Nat → Nat → Nat → E) (total : Nat → E) : Prop where
  first : ∀ j, j < dim → base 0 j = z j
  next : ∀ l, l + 1 < lanes → ∀ j, j < dim → base (l+1) j = frob width (base l j)
  input : ∀ l, l < lanes → ∀ i, i < width → prod l i 0 = c (i + width*l)
  step : ∀ l, l < lanes → ∀ i, i < width → ∀ j, j < dim →
    prod l i (j+1) = prod l i j * (1 + frob i (base l j) + r j)
  sum : ∀ l, l < lanes → total l = sumTo (fun i => prod l i dim) width

theorem packed_eq_dense {width lanes dim : Nat} {c z r : Nat → E}
    {base : Nat → Nat → E} {prod : Nat → Nat → Nat → E} {total : Nat → E}
    (h : Rows width lanes dim c z r base prod total) :
    sumTo total lanes = sumTo (dense dim c z r) (width*lanes) := by
  have bases (l : Nat) (hl : l < lanes) (j : Nat) (hj : j < dim) :
      base l j = frob (width*l) (z j) := by
    induction l with
    | zero => rw [Nat.mul_zero, h.first j hj]; rfl
    | succ l ih =>
      rw [h.next l hl j hj, ih (by omega), Nat.mul_succ, frob_add]
  rw [sumTo_mul_split]
  apply sumTo_congr
  intro l hl
  rw [h.sum l hl]
  apply sumTo_congr
  intro i hi
  unfold dense
  suffices ∀ n, n ≤ dim → prod l i n =
      chain (c (i + width*l)) (fun j => frob (i + width*l) (z j)) r n from this dim (by omega)
  intro n hn
  induction n with
  | zero => exact h.input l hl i hi
  | succ j ih =>
    rw [h.step l hl i hi j (by omega), ih (by omega), chain, bases l hl j (by omega)]
    rw [← frob_add, Nat.add_comm (width*l) i]

theorem terminal_weight {c z r : Nat → E} {base : Nat → Nat → E}
    {prod : Nat → Nat → Nat → E} {total : Nat → E}
    (h : Rows 20 16 23 c z r base prod total) (low target : E)
    (out : sumTo total 16 * low = target) :
    sumTo (dense 23 c z r) 320 * low = target := by
  rw [packed_eq_dense h] at out
  exact out

#assert_std_axioms terminal_weight
end PanZk.Zkvm.FoldedWeight
