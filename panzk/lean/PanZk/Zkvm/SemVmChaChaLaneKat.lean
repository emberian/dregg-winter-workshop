import PanZk.Zkvm.SemVmChaChaBook

/-! # `PanZk.Zkvm.SemVmChaChaLaneKat` — the RFC 8439 lane satisfies the hosted ChaCha20 block

One check of one lane: all 182 words of `rfcLane`, the 160 round sums included, satisfy
`chachaBlockCircuit`. The kernel has to build the emitted rows of `chacha20EncBlockProg` to
evaluate it (minutes and over 12 GB), so it is alone in this module and nothing imports it. -/

namespace PanZk.Zkvm.SemVmChaCha

open PanZk.Zkvm.WordCompile

/-- **The known-answer lane satisfies the hosted block.** -/
theorem tooth_rfc_lane_sat : chachaBlockCircuit.Sat rfcW := by
  decide +kernel

end PanZk.Zkvm.SemVmChaCha

#assert_std_axioms PanZk.Zkvm.SemVmChaCha.tooth_rfc_lane_sat
