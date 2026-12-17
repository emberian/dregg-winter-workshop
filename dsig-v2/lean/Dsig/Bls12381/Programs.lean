import Dsig.Bls12381.Frobenius
import Dsig.Bls12381.Curve
import Dsig.Curves.FieldProg

/-!
# `Dsig.Bls12381.Programs` — `G1` chord and tangent checks as field programs over `Fin p`

Straight-line programs (`Dsig.Curves.FieldProg.FOp`, the language `Dsig.Sidecar.Compile`
compiles into layered circuits over `Fin q`) that check one affine `G1` addition with a
witnessed slope, the way the aggregate key `Σ keys` is summed in a circuit:

* `chordCheck` on registers `x1 y1 x2 y2 l x3 y3`: registers `10`, `14`, `18` are
  `l (x2 - x1) - (y2 - y1)`, `l² - x1 - x2 - x3` and `l (x1 - x3) - y1 - y3` (`chordCheck_eval`);
* `tangentCheck` on registers `x1 y1 l x3 y3`: registers `10`, `14`, `18` are
  `2 y1 l - 3 x1²`, `l² - 2 x1 - x3` and `l (x1 - x3) - y1 - y3` (`tangentCheck_eval`).

`chord_sound` / `tangent_sound`: when the three residuals vanish (the circuit's zero checks) and
`x1 ≠ x2` (resp. `y1 + y1 ≠ 0`), `aff x3 y3` is the specification's `Pt.add` of the two points.
The slope is unique because `Fp.inv` inverts every nonzero element (`Fp.mul_inv`).
-/

namespace Dsig.Bls12381.Programs

open Dsig.Bls12381 Dsig.Curves.FieldProg

set_option autoImplicit false

/-- Chord residuals over `x1 y1 x2 y2 l x3 y3`. -/
def chordCheck : List FOp :=
  [.sub 2 0, .mul 4 7, .sub 3 1, .sub 8 9, .mul 4 4, .sub 11 0, .sub 12 2, .sub 13 5,
    .sub 0 5, .mul 4 15, .sub 16 1, .sub 17 6]

/-- Tangent residuals over `x1 y1 l x3 y3`. -/
def tangentCheck : List FOp :=
  [.add 1 1, .mul 5 2, .mul 0 0, .add 7 7, .add 8 7, .sub 6 9, .mul 2 2, .sub 11 0, .sub 12 0,
    .sub 13 3, .sub 0 3, .mul 2 15, .sub 16 1, .sub 17 4]

theorem chordCheck_wf : ProgWF 7 chordCheck := by decide

theorem tangentCheck_wf : ProgWF 5 tangentCheck := by decide

theorem chordCheck_eval (w : Nat → BitVec 64) (x1 y1 x2 y2 l x3 y3 : Fp) :
    let vs := evalProg w [x1, y1, x2, y2, l, x3, y3] chordCheck
    vs.getD 10 0 = l * (x2 - x1) - (y2 - y1) ∧ vs.getD 14 0 = l * l - x1 - x2 - x3 ∧
      vs.getD 18 0 = l * (x1 - x3) - y1 - y3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [evalProg, evalOp, chordCheck, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem tangentCheck_eval (w : Nat → BitVec 64) (x1 y1 l x3 y3 : Fp) :
    let vs := evalProg w [x1, y1, l, x3, y3] tangentCheck
    vs.getD 10 0 = (y1 + y1) * l - (x1 * x1 + x1 * x1 + x1 * x1) ∧
      vs.getD 14 0 = l * l - x1 - x1 - x3 ∧ vs.getD 18 0 = l * (x1 - x3) - y1 - y3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [evalProg, evalOp, tangentCheck, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

/-- A slope fixed by `l * d = n` with `d ≠ 0` is `n * d⁻¹`. -/
theorem slope_unique {l d n : Fp} (hd : d ≠ 0) (h : l * d = n) : n * Fp.inv d = l := by
  have hi := Fp.mul_inv hd
  rw [← h]; grind

/-- **Chord.** Vanishing chord residuals with `x1 ≠ x2` give `aff x3 y3 = aff x1 y1 + aff x2 y2`. -/
theorem chord_sound {x1 y1 x2 y2 l x3 y3 : Fp} (hx : x1 ≠ x2)
    (h1 : l * (x2 - x1) - (y2 - y1) = 0) (h2 : l * l - x1 - x2 - x3 = 0)
    (h3 : l * (x1 - x3) - y1 - y3 = 0) :
    Pt.add (.aff x1 y1) (.aff x2 y2) = .aff x3 y3 := by
  have hd : x2 - x1 ≠ 0 := fun h => hx (by grind)
  have hl := slope_unique hd (show l * (x2 - x1) = y2 - y1 by grind)
  simp only [Pt.add, hx, ite_false, FieldInv.inv, hl]
  congr 1 <;> grind

/-- **Tangent.** Vanishing tangent residuals with `y1 + y1 ≠ 0` give
`aff x3 y3 = aff x1 y1 + aff x1 y1`. -/
theorem tangent_sound {x1 y1 l x3 y3 : Fp} (hy : y1 + y1 ≠ 0)
    (h1 : (y1 + y1) * l - (x1 * x1 + x1 * x1 + x1 * x1) = 0) (h2 : l * l - x1 - x1 - x3 = 0)
    (h3 : l * (x1 - x3) - y1 - y3 = 0) :
    Pt.add (.aff x1 y1) (.aff x1 y1) = .aff x3 y3 := by
  have hd : 2 * y1 ≠ 0 := fun h => hy (by grind)
  have hl := slope_unique hd (show l * (2 * y1) = 3 * (x1 * x1) by grind)
  simp only [Pt.add, ite_true, hy, ite_false, FieldInv.inv, hl]
  congr 1 <;> grind

end Dsig.Bls12381.Programs
