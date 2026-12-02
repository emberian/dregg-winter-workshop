import Hfhss.ConcreteSecurity.Shipped.Planes6

/-!
# A planted row for the cost gate (`scripts/cost_gate_control/PlantedBallDecide.lean`)

The hybrid half of `planes6.classical`, closed by one `decide +kernel` over a bounded quantifier
(`∀ b ∈ blocks`, `List.decidableBAll`) instead of the chunked `hybridChunkOK` theorems the shipped row
uses. The statement is true and the file elaborates; `scripts/concrete_security_cost.py --control`
passes only if the gate rejects it for its peak memory. Not part of the `Hfhss` library.
-/

open Hfhss.ConcreteSecurity Hfhss.ConcreteSecurity.Shipped

theorem planted_ball_decide :
    ∀ b ∈ planes6.classical.blocks,
      blockOK planes6.params spikeClassical 0 1483 10 planes6.weights 508 2359 460 b = true := by
  decide +kernel
