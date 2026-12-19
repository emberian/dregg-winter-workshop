import Dsig.Compiler.ArxSkip
import Dsig.BinField.ChallengeField
/-!
# `Dsig.Compiler.ArxPinned` — the pinned skip coordinates of a challenge field

The ARX zerocheck (`Dsig.Compiler.ArxSkipSound`) fixes the low `count` row coordinates of its
point to public constants `point = [τ_0, …, τ_(count-1)]`, `τ_t = g_t / (1 + g_t)`, chosen so that
the `2^d` weights `eq(point[..d], b)` are `GF(2)`-independent for every `d ≤ count`: folding rows
with those weights then loses nothing. Independence bounds the count by the field's dimension
(`2^count ≤ bits`), so the count is a property of the field: `8` at `GF(2^320)` (`pinned320`,
from `Dsig.Compiler.ArxSkip`'s constants and theorems) and `7` at `GF(2^192)`.

`Pinned F` holds exactly what the zerocheck's soundness reads of these constants: the count, the
generators `gens` and the point with their lengths, `spec` (`τ_t (1 + g_t) = g_t`, from which
`1 - τ_t ≠ 0`, `ArxSkip.prodL_ne_zero`) and `independent`. `zero_iff` is the form the zerocheck
uses (`ArxSkip.pinned_zero_iff` at `pinned320`).
-/

namespace Dsig.Compiler.ArxPinned

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing Dsig.Piop.Twist Dsig.BinField

/-- **The pinned skip coordinates of a challenge field.** `point` is `τ_t = g_t / (1 + g_t)` for
the generators `gens`, `count` of each, and for every `d ≤ count` a `GF(2)`-combination of the
weights `eq(point[..d], b)`, `b < 2^d`, that sums to zero is empty. Each field's instance proves
`spec` and `independent` for its own constants (`pinned320` at `GF(2^320)`). -/
structure Pinned (F : ChallengeField) where
  /-- The number of pinned coordinates. -/
  count : Nat
  /-- The monomial generators, low row variable first. -/
  gens : List F.E
  /-- The pinned coordinates, `τ_t = g_t / (1 + g_t)` (`ax_pin_pt`, `SkipDomain::pin_point`). -/
  point : List F.E
  gens_length : gens.length = count
  point_length : point.length = count
  /-- `τ_t (1 + g_t) = g_t`. -/
  spec : ∀ p ∈ point.zip gens, mul p.1 (add one p.2) = p.2
  /-- The pinned weights are `GF(2)`-independent. -/
  independent : ∀ d, d ≤ count → ∀ c : Nat → Bool,
    sumTo (fun b => if c b then eqTab (point.take d) b else zero) (2 ^ d) = zero →
      ∀ b, b < 2 ^ d → c b = false

namespace Pinned

variable {F : ChallengeField} (S : Pinned F)

/-- A selection of the pinned weights sums to zero exactly when it selects nothing. -/
theorem zero_iff (d : Nat) (hd : d ≤ S.count) (p : Nat → Bool) :
    sumTo (fun b => if p b then eqTab (S.point.take d) b else zero) (2 ^ d) = zero ↔
      ∀ b, b < 2 ^ d → p b = false :=
  ⟨S.independent d hd p, fun h => sumTo_eq_zero _ fun b hb => by rw [h b hb]; rfl⟩

theorem pairs_fst (d : Nat) : ((S.point.zip S.gens).take d).map Prod.fst = S.point.take d := by
  rw [List.map_take, List.map_fst_zip (by rw [S.point_length, S.gens_length]; exact Nat.le_refl _)]

theorem pairs_snd (d : Nat) : ((S.point.zip S.gens).take d).map Prod.snd = S.gens.take d := by
  rw [List.map_take, List.map_snd_zip (by rw [S.point_length, S.gens_length]; exact Nat.le_refl _)]

end Pinned

open Dsig.Compiler.ArxSkip in
/-- **`GF(2^320)`'s pinned coordinates**: the eight constants of `Dsig.Compiler.ArxSkip`
(`pinGens = [θ, θ^2, θ^4, X, X^2, X^4, Y, Y^2]`, `pinPoint`), with `ArxSkip.pinPoint_spec` and
`ArxSkip.pinned_independent`. -/
def pinned320 : Pinned bin320 where
  count := 8
  gens := pinGens
  point := pinPoint
  gens_length := pinGens_length
  point_length := pinPoint_length
  spec := pinPoint_spec
  independent := pinned_independent

example : pinned320.count = 8 := rfl
example : pinned320.point = Dsig.Compiler.ArxSkip.pinPoint := rfl

#assert_std_axioms Pinned.zero_iff Pinned.pairs_fst Pinned.pairs_snd pinned320

end Dsig.Compiler.ArxPinned
