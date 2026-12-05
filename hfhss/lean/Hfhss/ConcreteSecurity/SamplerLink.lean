import Hfhss.ConcreteSecurity.Rows
import Hfhss.CompactMlweDistributions

/-!
# From the samplers to the views (`ConcreteSecurity/SamplerLink.lean`)

1. Compact Matrix-LWE (`compact_mlwe.rs`): `Rows.lean` starts from the per-custodian weight vectors
   `1 : 4 : 1` and `1 : 6 : 1`. `CompactMlweDistributions.lean` transcribes `keygen_share` and
   `sample_noise` and enumerates their uniform inputs.
2. Tier-1 subring RLWE (`subring_ct_pt.rs:38-43`): `pt6_ternary` draws `st.next_mod(3) - 1`, uniform
   on `{-1, 0, +1}` with weights `[1, 1, 1]` (`var = 2/3` per honest share/noise, `4/3` for one-corrupt
   with 2 honest custodians, `2` for joint with 3 honest custodians). This file links the uniform
   ternary sampler directly to the Tier-1 share-sum weight vectors and variances.
-/

namespace Hfhss.ConcreteSecurity

open Hfhss.CompactMlweDistributions

/-- `Views.cmlweShare` lists how many of the six `keygen_share` inputs give `-1`, `0`, `+1`. -/
theorem cmlweShare_from_sampler :
    Views.cmlweShare = [count secretValues (-1), count secretValues 0, count secretValues 1] := by decide

/-- `Views.cmlweNoise` lists how many of the eight `sample_noise` inputs give `-1`, `0`, `+1`. -/
theorem cmlweNoise_from_sampler :
    Views.cmlweNoise = [count noiseValues (-1), count noiseValues 0, count noiseValues 1] := by decide

/-- `subring_ct_pt.rs::pt6_ternary`: `st.next_mod(3) - 1` on `{0, 1, 2}`. -/
def pt6TernaryRule (r : Nat) : Int := (r : Int) - 1

/-- Enumerated outputs of `pt6_ternary` over uniform `r ∈ {0, 1, 2}`. -/
def pt6TernaryValues : List Int := (List.range 3).map pt6TernaryRule

/-- Per-custodian weight vector of `pt6_ternary`: uniform ternary `[1, 1, 1]`. -/
def pt6TernaryWeights : List Nat :=
  [count pt6TernaryValues (-1), count pt6TernaryValues 0, count pt6TernaryValues 1]

theorem pt6TernaryWeights_eq : pt6TernaryWeights = [1, 1, 1] := by decide

/-- Tier-1 one-corrupt view (2 honest custodians): share-sum weights `[1, 2, 3, 2, 1]`, variance `4/3`. -/
theorem pt6_oneCorrupt_from_sampler :
    Views.shareSum pt6TernaryWeights 2 = [1, 2, 3, 2, 1] ∧
      Views.VarianceIs (Views.shareSum pt6TernaryWeights 2) 4 3 := by decide

/-- Tier-1 joint view (3 honest custodians): share-sum weights `[1, 3, 6, 7, 6, 3, 1]`, variance `2`. -/
theorem pt6_joint_from_sampler :
    Views.shareSum pt6TernaryWeights 3 = [1, 3, 6, 7, 6, 3, 1] ∧
      Views.VarianceIs (Views.shareSum pt6TernaryWeights 3) 2 1 := by decide

/-- Tier-1 two-corrupt view (1 honest custodian): weights `[1, 1, 1]`, variance `2/3`. -/
theorem pt6_twoCorrupt_from_sampler :
    Views.shareSum pt6TernaryWeights 1 = [1, 1, 1] ∧
      Views.VarianceIs (Views.shareSum pt6TernaryWeights 1) 2 3 := by decide

end Hfhss.ConcreteSecurity
