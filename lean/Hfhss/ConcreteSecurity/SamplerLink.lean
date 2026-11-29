import Hfhss.ConcreteSecurity.Rows
import Hfhss.CompactMlweDistributions

/-!
# From the samplers to the views (`ConcreteSecurity/SamplerLink.lean`)

`Rows.lean` starts from the per-custodian weight vectors `1 : 4 : 1` and `1 : 6 : 1`.
`CompactMlweDistributions.lean` transcribes `keygen_share` and `sample_noise` and enumerates their
uniform inputs. This file joins the two: the weight vectors are the value counts of the samplers, so
the chain is sampler rule → per-custodian weights → share-sum view (`Views.ViewOK`) → `RowBound`.
-/

namespace Hfhss.ConcreteSecurity

open Hfhss.CompactMlweDistributions

/-- `Views.cmlweShare` lists how many of the six `keygen_share` inputs give `-1`, `0`, `+1`. -/
theorem cmlweShare_from_sampler :
    Views.cmlweShare = [count secretValues (-1), count secretValues 0, count secretValues 1] := by decide

/-- `Views.cmlweNoise` lists how many of the eight `sample_noise` inputs give `-1`, `0`, `+1`. -/
theorem cmlweNoise_from_sampler :
    Views.cmlweNoise = [count noiseValues (-1), count noiseValues 0, count noiseValues 1] := by decide

end Hfhss.ConcreteSecurity
