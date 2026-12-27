-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.Sound
import SolanaLift.TrjittBatch.Fused

namespace SolanaLift.TrjittBatch.Emit
open Trjitt.Ir

/-- The compiler uses this instance of the simulation. -/
def production_refines {n : Nat} {xs : Fin n → Invocation} :=
  @fused_and_mapped n xs FusedPipeline.optimizePackedFusedFull

#assert_std_axioms production_refines
end SolanaLift.TrjittBatch.Emit
