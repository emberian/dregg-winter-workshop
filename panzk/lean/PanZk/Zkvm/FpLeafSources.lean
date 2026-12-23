import PanZk.Zkvm.FpRaggedAlgebra
import Dsig.Tactics.StdAxioms

/-! Source points for the two public word oracles in a parallel fixed-point
leaf. The native `ragged_points` parser checks absorbed messages and squeeze
boundaries before `append_word_claims` builds these points. Here the views are
receiver-pinned data: a later `BookSem` extraction must establish the pin
equalities from the emitted book. -/

namespace PanZk.Zkvm.FpLeafSources

open Dsig.BinField
open Dsig.Piop CommRingOps LawfulCommRing

set_option autoImplicit false

abbrev E := BinExt320

/-- The exact source point layout of `append_word_claims`. -/
structure WordSource where
  row : List E
  rho : List E
  side : E × E
  wiringPoint : List E
  constantsPoint : List E
  wiringPin : wiringPoint = rho ++ row ++ [side.1, side.2]
  constantsPin : constantsPoint = row ++ [side.1, side.2]

/-- A receiver view is pinned to the child verifier's squeeze stream.
`outer` and `inner` are the draw indices produced by `ragged_points`;
the source slices use the same row/segment widths as the active word system.
Both are prefixes: the batch has one outer and one inner sum-check, and a region
reads the first coordinates of each point. -/
structure PinnedRaggedView where
  squeezed : Nat → E
  outer : List Nat
  inner : List Nat
  rowWidth : Nat
  segmentWidth : Nat
  row : List E
  rho : List E
  rowPin : row = (outer.map squeezed).take rowWidth
  rhoPin : rho = (inner.map squeezed).take segmentWidth

/-- For a source built from the pinned views, the two oracle points contain
exactly the child-derived outer and inner challenges. -/
theorem source_points_of_pinned_view (v : PinnedRaggedView) (s : WordSource)
    (hrow : s.row = v.row) (hrho : s.rho = v.rho) :
    s.wiringPoint =
      (v.inner.map v.squeezed).take v.segmentWidth ++
        (v.outer.map v.squeezed).take v.rowWidth ++ [s.side.1, s.side.2] ∧
    s.constantsPoint =
      (v.outer.map v.squeezed).take v.rowWidth ++ [s.side.1, s.side.2] := by
  constructor
  · rw [s.wiringPin, hrho, hrow, v.rhoPin, v.rowPin]
  · rw [s.constantsPin, hrow, v.rowPin]

/-- The Boolean side selector has the three coefficients used at the pole
`γ = 1`; the fourth side is zero. -/
def sideWeights (x y : E) : E × E × E × E :=
  ((1 + x) * (1 + y), x * (1 + y), (1 + x) * y, x * y)

/-- The native `side_selectors` pole branch queries `(0,0)`, `(1,0)`,
and `(0,1)` separately, with no new challenge draw. The zero fourth side
cannot contribute to any of these evaluations. -/
theorem pole_three_boolean_sides (A B C : E) :
    ((1+0)*(1+0))*A + (0*(1+0))*B + ((1+0)*0)*C = A ∧
    ((1+1)*(1+0))*A + (1*(1+0))*B + ((1+1)*0)*C = B ∧
    ((1+0)*(1+1))*A + (0*(1+1))*B + ((1+0)*1)*C = C := by
  have hchar : (1 : E) + 1 = 0 := by decide +kernel
  grind

/-- For the contracted probe, one evaluation of either public oracle at
`(x,x²)` recovers A + γ B + γ² C after multiplication by `(1+γ)³`.
The explicit inverse equation is the only field premise needed here. -/
theorem contracted_three_sides (γ x A B C : E)
    (hinv : (1 + γ) * (1 + x) = 1)
    (_hx : (1 + γ) * x = γ) :
    ((1 + γ) * (1 + γ) * (1 + γ)) *
      (((1 + x) * (1 + x*x)) * A +
       (x * (1 + x*x)) * B +
       ((1 + x) * (x*x)) * C) =
      A + γ*B + (γ*γ)*C := by
  grind

/-- At every non-pole challenge, the native selector `γ/(1+γ)` has the
two denominator identities required by the contraction theorem. -/
theorem selector_denominator (γ : E) (hγ : γ ≠ 1) :
    let x := γ * LawfulField.inv (1 + γ)
    (1 + γ) * (1 + x) = 1 ∧ (1 + γ) * x = γ := by
  have hchar : (1 : E) + 1 = 0 := by decide +kernel
  have hd : (1 : E) + γ ≠ 0 := by
    intro h
    grind
  have hcancel : (1 + γ) * LawfulField.inv (1 + γ) = (1 : E) :=
    LawfulField.mul_inv_cancel (1 + γ) hd
  grind

theorem contracted_from_gamma (γ A B C : E) (hγ : γ ≠ 1) :
    let x := γ * LawfulField.inv (1 + γ)
    ((1 + γ) * (1 + γ) * (1 + γ)) *
      (((1 + x) * (1 + x*x)) * A +
       (x * (1 + x*x)) * B +
       ((1 + x) * (x*x)) * C) =
      A + γ*B + (γ*γ)*C := by
  obtain ⟨hinv, hx⟩ := selector_denominator γ hγ
  exact contracted_three_sides γ (γ * LawfulField.inv (1 + γ)) A B C hinv hx

#assert_std_axioms source_points_of_pinned_view
#assert_std_axioms pole_three_boolean_sides
#assert_std_axioms contracted_three_sides
#assert_std_axioms selector_denominator
#assert_std_axioms contracted_from_gamma

end PanZk.Zkvm.FpLeafSources
