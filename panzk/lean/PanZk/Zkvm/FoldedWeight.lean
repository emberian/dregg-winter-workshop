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

namespace PanZk.Zkvm.FoldedWeight
open Dsig.Piop.Twist Dsig.BinField

/-- Three low Boolean coordinates select one of the eight words in
    an extension slot. The identity also holds at non-Boolean points. -/
private theorem slot_eq (x y z : E) (hi : List E) (s i : Nat) (h : i < 8) :
    eqTab ([x,y,z] ++ hi) (i + 8*s) = eqTab [x,y,z] i * eqTab hi s := by
  change _ = Dsig.Piop.CommRingOps.mul (eqTab [x,y,z] i) (eqTab hi s)
  simp only [List.cons_append, List.nil_append, eqTab]
  rw [show (i+8*s)%2 = i%2 by omega, show (i+8*s)/2%2 = i/2%2 by omega,
    show (i+8*s)/2/2%2 = i/2/2%2 by omega, show (i+8*s)/2/2/2 = s by omega]
  simp only [Dsig.Piop.LawfulCommRing.mul_one, Dsig.Piop.LawfulCommRing.mul_assoc]

/-- For any aligned copy list, precontract the five live limb selectors
    once per position in the list. The source and destination may alias,
    repeat or appear out of order. The list weight uses stride five, while
    the physical addresses use stride eight. -/
theorem slot_query (x y z : E) (hi : List E) (pair : Nat → E)
    (src dst : Nat → Nat) (n : Nat) :
    sumTo (fun j => sumTo (fun i =>
      pair (i+5*j) * (eqTab ([x,y,z] ++ hi) (i+8*src j) +
                      eqTab ([x,y,z] ++ hi) (i+8*dst j))) 5) n =
    sumTo (fun j => (eqTab hi (src j) + eqTab hi (dst j)) *
      sumTo (fun i => pair (i+5*j) * eqTab [x,y,z] i) 5) n := by
  apply sumTo_congr
  intro j _
  refine Eq.trans ?_ (sumTo_mul_left (eqTab hi (src j) + eqTab hi (dst j))
    (fun i => pair (i+5*j) * eqTab [x,y,z] i) 5)
  apply sumTo_congr
  intro i h
  rw [slot_eq x y z hi (src j) i (by omega), slot_eq x y z hi (dst j) i (by omega)]
  change _ = (eqTab hi (src j) + eqTab hi (dst j)) * (pair (i+5*j) * eqTab [x,y,z] i)
  grind

#assert_std_axioms slot_query
end PanZk.Zkvm.FoldedWeight

namespace PanZk.Zkvm.FoldedWeight
open PanZk.Zkvm.BinExtRecursion

/-- One row of the word finals followed by the extension finals. The row
    carries its group's challenge and its registered constant contribution. -/
structure FinalRow where
  a : E
  b : E
  c : E
  gamma : E
  constSum : E

/-- Forward powers as used by `UnifiedStepCo::linear_query`. -/
def forward (α p : E) : List E → E
  | [] => 0
  | v :: vs => p * v + forward α (p * α) vs

/-- The circuit folds from the last FFT value towards the first term. -/
def horner (α : E) : List E → E
  | [] => 0
  | v :: vs => v + α * horner α vs

def FinalRow.native (r : FinalRow) : E :=
  r.a + r.gamma * r.b + (r.gamma * r.gamma) * r.c + r.constSum

def FinalRow.circuit (r : FinalRow) : E :=
  r.a + r.gamma * (r.b + r.gamma * r.c)

/-- The link consumes one power even though only the receiver computes
    its contribution. The lookup and FFT terms consume another five
    before the receiver's public transcript evaluation. -/
private theorem split_tail (α p link t read ind cw coeffs tr : E) (rows : List FinalRow) :
    forward α p (rows.map FinalRow.native ++ [link,t,read,ind,cw,coeffs,tr]) =
      forward α p (rows.map FinalRow.constSum ++ [link,0,0,0,0,0,tr]) +
      p * horner α (rows.map FinalRow.circuit ++ [0,t,read,ind,cw,coeffs]) := by
  induction rows generalizing p with
  | nil =>
    simp only [List.map_nil, List.nil_append, forward, horner]
    grind
  | cons r rs ih =>
    simp only [List.map_cons, List.cons_append, forward, horner]
    rw [ih]
    unfold FinalRow.native FinalRow.circuit
    grind

/-- SFQ1's target equals the original single-table target for any sequence
    of finals. This includes the four prior claims, the exact link power
    and the two public corrections, with no restriction on α. -/
theorem projected_target (α v₀ v₁ v₂ v₃ link t read ind cw coeffs tr : E) (rows : List FinalRow) :
    forward α 1 ([v₀,v₁,v₂,v₃] ++ rows.map FinalRow.native ++ [link,t,read,ind,cw,coeffs,tr]) =
      horner α [v₀,v₁,v₂,v₃] +
      (forward α (frob 2 α) (rows.map FinalRow.constSum ++ [link,0,0,0,0,0,tr]) +
       frob 2 α * horner α (rows.map FinalRow.circuit ++ [0,t,read,ind,cw,coeffs])) := by
  rw [← split_tail]
  simp only [List.cons_append, List.nil_append, forward, horner]
  have scale : (1 * α * α * α * α) = frob 2 α := by
    rw [frob_eq_pow_binExt320]
    grind
  rw [scale]
  grind

#assert_std_axioms projected_target
end PanZk.Zkvm.FoldedWeight
