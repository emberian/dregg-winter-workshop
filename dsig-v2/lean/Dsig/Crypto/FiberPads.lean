import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.FiberPads`

Two facts behind the single hiding opening proposed in `dsig-v2/notes/hiding.md`, section 5: the
transparent opening (`crates/dsig-binfield/src/pcs.rs`) on a table that also holds uniform words.
The experiment is `crates/dsig-binfield/src/pcs_fiber_pads.rs`; this module states the two
identities it rests on. It is not a zero-knowledge statement for an opening: nothing here speaks
of more than two opened positions, of the uniform rows' span, of the Merkle trees or of
Fiat-Shamir.

## Pads and the message subspace

The code symbol at a domain point `x` is the table's multilinear extension at
`(What_0 x, .., What_(k-1) x)`. The table's word `0` has weight `padWeight ws = prod (1 + w_i)` in
it.

* `padWeight_eq_zero`: if some coordinate is `1` the weight is `0` (characteristic 2), so the
  symbol does not read the word (`symbol_ignores_pad`). On the first `2^k` points of the domain
  every point other than `0` has a coordinate equal to `1`: that is the tooth for pads at the low
  end of the table.
* `one_pad_explains`: where the weight is a unit, a shift of the pad takes the symbol to any
  value. `two_pads_explain`: a block of two pads does it for two positions whose first
  coordinates differ by a unit, the rest of the weight being a unit at each.

## The affine fold and the rows of the first stage

A fold takes `f = f_e + Y f_o` to `f_e + (alpha + beta Y') f_o`, `Y' ` the next coordinate, with
`Y * Y = a * Y' + Y`.

* `affine_split`: a row with weight `c0 + c1 Y` contributes `c0 f_e + a c1 Y' f_o` to the even
  part and `c0 f_o + c1 f_e + c1 f_o` to the odd part.
* `affine_fold_weights`: after the fold its two halves have weights `foldEven` and `foldOdd`,
  again of the form `c0 + c1 Y'`. So after any number of folds the message is
  `sum_u (c_u0 + c_u1 Y) f_u`: one coefficient longer than a row.
* `plain_fold_keeps_constants`, `affine_fold_leaves_constants`: with `beta = 0` a constant weight
  stays constant, and with the affine fold it does not (the odd half of weight `1` gets `beta`).
-/

namespace Dsig.Crypto.FiberPads

set_option autoImplicit false

open Lean.Grind

section Pads

variable {F : Type} [CommRing F]

/-- `prod_i (1 + w_i)`: the weight of the table's word `0` in the symbol at coordinates `ws`. -/
def padWeight : List F → F
  | [] => 1
  | w :: ws => (1 + w) * padWeight ws

/-- A coordinate equal to `1` kills the weight. -/
theorem padWeight_eq_zero (h2 : (2 : F) = 0) : ∀ ws : List F, (1 : F) ∈ ws → padWeight ws = 0
  | [], h => by cases h
  | w :: ws, h => by
    simp only [padWeight]
    rcases List.mem_cons.mp h with h1 | h1
    · have hw : (1 : F) + w = 0 := by rw [← h1]; grind
      rw [hw]; grind
    · rw [padWeight_eq_zero h2 ws h1]; grind

/-- A symbol as its pad's part and the rest. -/
def symbol (ws : List F) (pad rest : F) : F := padWeight ws * pad + rest

/-- Where a coordinate is `1`, no pad changes the symbol. -/
theorem symbol_ignores_pad (h2 : (2 : F) = 0) (ws : List F) (h : (1 : F) ∈ ws) (pad pad' rest : F) :
    symbol ws pad rest = symbol ws pad' rest := by
  simp only [symbol, padWeight_eq_zero h2 ws h]; grind

/-- Where the weight is a unit, the pad shifted by `inv * (rest + rest')` gives the data `rest'`
the symbol of the data `rest`. -/
theorem one_pad_explains (h2 : (2 : F) = 0) (ws : List F) (inv : F) (hinv : padWeight ws * inv = 1)
    (pad rest rest' : F) :
    symbol ws (pad + inv * (rest + rest')) rest' = symbol ws pad rest := by
  simp only [symbol]
  have h : padWeight ws * (pad + inv * (rest + rest')) = padWeight ws * pad + (padWeight ws * inv) * (rest + rest') := by
    grind
  rw [h, hinv]; grind

/-- Two positions with first coordinates `y1`, `y2` and a block of two pads `p0`, `p1`: each
position reads `(1 + y) p0 + y p1` (times a unit, taken into the targets). With `y1 + y2` a unit
the block reaches any two targets. -/
theorem two_pads_explain (h2 : (2 : F) = 0) (y1 y2 d t1 t2 : F) (hd : (y1 + y2) * d = 1) :
    ∃ p0 p1 : F, (1 + y1) * p0 + y1 * p1 = t1 ∧ (1 + y2) * p0 + y2 * p1 = t2 := by
  refine ⟨t1 + y1 * (d * (t1 + t2)), t1 + y1 * (d * (t1 + t2)) + d * (t1 + t2), ?_, ?_⟩
  · grind
  · have h : (1 + y2) * (t1 + y1 * (d * (t1 + t2))) + y2 * (t1 + y1 * (d * (t1 + t2)) + d * (t1 + t2))
        = t1 + ((y1 + y2) * d) * (t1 + t2) + 2 * (y2 * (t1 + y1 * (d * (t1 + t2)))) := by grind
    rw [h, hd, h2]; grind

/-- With equal first coordinates the two positions read the same combination of the block, so two
different targets are out of reach. -/
theorem two_pads_do_not_explain_equal_coordinates (y t1 t2 : F) (ht : t1 ≠ t2) :
    ¬ ∃ p0 p1 : F, (1 + y) * p0 + y * p1 = t1 ∧ (1 + y) * p0 + y * p1 = t2 := by
  rintro ⟨p0, p1, h1, h2⟩
  exact ht (h1.symm.trans h2)

end Pads

section AffineFold

variable {F : Type} [CommRing F]

/-- The weight of the even half after a fold at `(alpha, beta)`, as `(constant, coefficient of Y')`. -/
def foldEven (c0 c1 alpha beta : F) : F × F := (c0 + alpha * c1, beta * c1)

/-- The weight of the odd half after a fold at `(alpha, beta)`. -/
def foldOdd (a c0 c1 alpha beta : F) : F × F := (alpha * (c0 + c1), a * c1 + beta * (c0 + c1))

/-- A row `f_e + Y f_o` under a weight `c0 + c1 Y`, split into even and odd parts. -/
theorem affine_split (a Y Y' c0 c1 fe fo : F) (hY : Y * Y = a * Y' + Y) :
    (c0 + c1 * Y) * (fe + Y * fo) = (c0 * fe + a * c1 * Y' * fo) + Y * (c0 * fo + c1 * fe + c1 * fo) := by
  have h : (c0 + c1 * Y) * (fe + Y * fo) = c0 * fe + Y * (c0 * fo + c1 * fe) + c1 * fo * (Y * Y) := by grind
  rw [h, hY]; grind

/-- The fold `even + (alpha + beta Y') odd` of that row: its halves under `foldEven`, `foldOdd`. -/
theorem affine_fold_weights (a Y' c0 c1 alpha beta fe fo : F) :
    (c0 * fe + a * c1 * Y' * fo) + (alpha + beta * Y') * (c0 * fo + c1 * fe + c1 * fo)
      = ((foldEven c0 c1 alpha beta).1 + (foldEven c0 c1 alpha beta).2 * Y') * fe
        + ((foldOdd a c0 c1 alpha beta).1 + (foldOdd a c0 c1 alpha beta).2 * Y') * fo := by
  simp only [foldEven, foldOdd]; grind

/-- The plain fold (`beta = 0`) keeps a constant weight constant. -/
theorem plain_fold_keeps_constants (a c0 alpha : F) :
    (foldEven c0 0 alpha 0).2 = 0 ∧ (foldOdd a c0 0 alpha 0).2 = 0 := by
  simp only [foldEven, foldOdd]; constructor <;> grind

/-- The affine fold does not: the odd half of the weight `1` gets the coefficient `beta`. -/
theorem affine_fold_leaves_constants (a alpha beta : F) : (foldOdd a 1 0 alpha beta).2 = beta := by
  simp only [foldOdd]; grind

end AffineFold

/-- The hypothesis of `affine_split` holds somewhere: `Y = 2`, `a = 1`, `Y' = 2` in `Int`. -/
example : (5 + 7 * 2) * ((3 : Int) + 2 * 11) = (5 * 3 + 1 * 7 * 2 * 11) + 2 * (5 * 11 + 7 * 3 + 7 * 11) :=
  affine_split 1 2 2 5 7 3 11 (by decide)

/-- `one_pad_explains` at a point with no coordinate `1`, over `GF(2)`: coordinates all `0`. -/
example : symbol [(0 : BitVec 1), 0] (1 + 1 * (0 + 1)) 1 = symbol [(0 : BitVec 1), 0] 1 0 :=
  one_pad_explains (by decide) _ 1 (by decide) 1 0 1

/-- The tooth, over `GF(2)`: at coordinates `(0, 1)` two tables that differ have different symbols
whatever the pads. -/
example : ∀ pad pad' : BitVec 1, symbol [(0 : BitVec 1), 1] pad 0 ≠ symbol [(0 : BitVec 1), 1] pad' 1 := by
  decide

#assert_std_axioms padWeight_eq_zero
#assert_std_axioms symbol_ignores_pad
#assert_std_axioms one_pad_explains
#assert_std_axioms two_pads_explain
#assert_std_axioms two_pads_do_not_explain_equal_coordinates
#assert_std_axioms affine_split
#assert_std_axioms affine_fold_weights
#assert_std_axioms plain_fold_keeps_constants
#assert_std_axioms affine_fold_leaves_constants

end Dsig.Crypto.FiberPads
