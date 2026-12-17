import PanZk.Authmesh.CapFoldSlabEmit

/-! `lake exe capfold-emit OUT.slbc`: writes `capFoldSlbc`, the `SLBC` v1 bytes of
`PanZk.Authmesh.CapFold.capFoldSlabCircuit capFoldDepth`, which `qsag-cred` embeds as
`cap_fold::CAP_ATTENUATION_D4_SLBC` (`qsag/crates/qsag-cred/descriptors/cap_attenuation_d4.slbc`). -/

def main (args : List String) : IO UInt32 :=
  PanZk.Authmesh.CapFold.emitMain args
