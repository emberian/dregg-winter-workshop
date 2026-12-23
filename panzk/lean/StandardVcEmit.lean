import PanZk.Passkey.StandardVcEmit

/-- `standard-vc-emit <dir>`: the SD-JWT and mDL credential circuits (`PanZk.Passkey.StandardVcEmit`). -/
def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: standard-vc-emit <dir>"; return 2
  IO.FS.createDirAll dir
  PanZk.Passkey.StandardVc.emit1 dir "vc_sdjwt" PanZk.Passkey.StandardVc.sdJwtSize
  PanZk.Passkey.StandardVc.emit1 dir "vc_mdl" PanZk.Passkey.StandardVc.mdlSize
  return 0
