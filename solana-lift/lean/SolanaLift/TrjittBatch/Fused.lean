-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.Compile
import Trjitt.Ir.FusedPipeline

namespace SolanaLift.TrjittBatch.Emit
open Trjitt.Ir SolanaLift.Path.RunDump

/-- Production entry point, fixed to the verified full optimizer. -/
def compile (d : Run) := compileWith FusedPipeline.optimizePackedFusedFull.run d

end SolanaLift.TrjittBatch.Emit
