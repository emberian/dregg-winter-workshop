module
public import Qsag.Protocol.Aggregation.ZkHemV2
public import Qsag.Coding.RateHalfJohnson
import Qsag.Tactic.AssuranceKit

/-!
# Hiding of the rate-1/2 Stage 0 at the Johnson-radius budget

The simulation of the opened Stage-0 symbols and the exposed mask values
(`v2_opened_symbols_and_mask_values_perfectly_simulated`, Lemma V2.2) quantifies over the opened
points and the exposed points; it does not mention a decoder, a list or an agreement threshold.
Its only resource is the blinding polynomial, with one base-field coefficient per opened symbol
and five per exposed `E`-value. Moving the soundness analysis from unique decoding to the
Johnson list therefore leaves the hiding argument unchanged; what changes is the number of opened
fibers, and the layout sizes the blinders from it (`blind_cells_for`, `blindCells`).

`rateHalfJohnson_view_simulated` instantiates Lemma V2.2 at the certified rate-1/2 budget
`RateHalfJohnson.queries`: the blinder count of the layout equals the coefficient count the
simulation consumes, and the opened symbols and mask values are perfectly simulated.
`johnson_budget_needs_fewer_blinders` checks that the Johnson budget opens fewer fibers than the
unique-decoding witness `rateHalfWitness`, so its blinder allocation is not what the new layout uses.
-/

public section
namespace Qsag.ZkHemV2.RateHalfJohnsonHiding
set_option autoImplicit false
open CommRingOps RoundPoly
open Qsag.ZkHem (vadd)

/-- **Hiding at the Johnson-radius budget.** For a table of `2^logCells` cells, `Q` the
    rate-1/2 Stage-0 query count of `RateHalfJohnson.table` (certified for `16 ≤ logCells ≤ 28` by
    `table_certified`, and `0` elsewhere) and `s` its folds, any `Q 2^s` opened base points and
    `maskPoints 2^s` exposed points with duplicate-free blinding points are perfectly simulated by
    a uniform blinder with exactly `blindCells s Q` coefficients. -/
theorem rateHalfJohnson_view_simulated (logCells : Nat) (qs : List Goldilocks)
    (ys : List QuinticGoldilocks)
    (hq : qs.length = RateHalfJohnson.queries logCells * 2 ^ Beep.stage0Folds logCells)
    (hy : ys.length = maskPoints * 2 ^ Beep.stage0Folds logCells)
    (hnd : (blindPoints qs ys).Nodup) :
    blindCells (Beep.stage0Folds logCells) (RateHalfJohnson.queries logCells) =
        qs.length + 5 * ys.length ∧
      CoinBijectionSimulated
        (fun (d : {us : List Goldilocks // us.length = qs.length} ×
            {vs : List QuinticGoldilocks // vs.length = ys.length})
          (cs : {cs : List Goldilocks // cs.length = qs.length + 5 * ys.length}) =>
          (vadd d.1.1 (qs.map (evalCoeffs cs.1)),
            vadd d.2.1 (ys.map (evalCoeffs (cs.1.map QuinticGoldilocks.ofBase)))))
        (fun (o : {us : List Goldilocks // us.length = qs.length} ×
            {vs : List QuinticGoldilocks // vs.length = ys.length}) => (o.1.1, o.2.1)) :=
  ⟨blindCells_eq_blinding_count _ _ qs ys hq hy,
    v2_opened_symbols_and_mask_values_perfectly_simulated qs ys hnd⟩

/-- The certified budget needs strictly fewer blinders than the query count of the unique-decoding
    witness `rateHalfWitness` at every size. -/
theorem johnson_budget_needs_fewer_blinders :
    (List.range 13).all (fun i =>
      decide (blindCells (Beep.stage0Folds (16 + i)) (RateHalfJohnson.queries (16 + i)) <
        blindCells (Beep.stage0Folds (16 + i)) (rateHalfWitness (16 + i)).queries)) = true := by
  decide +kernel

#verify_constructive Qsag.ZkHemV2.RateHalfJohnsonHiding.rateHalfJohnson_view_simulated
  Qsag.ZkHemV2.RateHalfJohnsonHiding.johnson_budget_needs_fewer_blinders

end Qsag.ZkHemV2.RateHalfJohnsonHiding
end
