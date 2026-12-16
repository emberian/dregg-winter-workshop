import LeanSVM.Verify.DiffOracle
open LeanSVM.Verify.DiffOracle

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected vector directory")
  let accepts ← IO.FS.readBinFile (dir ++ "/accepts")
  let encode ← IO.FS.readBinFile (dir ++ "/encode")
  let vectors ← IO.FS.readBinFile (dir ++ "/vectors")
  unless vectors.size == 56 * 284 do throw (IO.userError "length")
  for i in [0:56] do
    let at0 := 284 * i
    let input := vectors.extract at0 (at0 + 181)
    let steps := vectors[at0 + 283]!.toNat
    let r : SbpfReq := { bytes := accepts, rodata := input, cuBudget := steps
                         initRegs := [(1,8), (2,96)], runOnVerify := false }
    let a := evalSbpf r
    unless a.verifyTag == "ok" && a.vmTag == "halted" && a.cuUsed == steps &&
           a.r0 == vectors[at0 + 282]!.toUInt64 do
      throw (IO.userError s!"accepts {i} {repr a}")
    let e := evalSbpf { r with bytes := encode, cuBudget := 30, initRegs := [(1,0x1000), (2,96)]
                               watchAddrs := (List.range 13).map (fun j => 0x1000 + (8*j).toUInt64) }
    unless e.verifyTag == "ok" && e.vmTag == "halted" && e.cuUsed == 30 do
      throw (IO.userError s!"encode {i} {repr e}")
    for (_, w) in e.memWords, j in [0:13] do
      for k in [0:8] do
        let idx := j * 8 + k
        let expected := if idx < 101 then vectors[at0 + 181 + idx]! else 0
        unless (w >>> (k * 8).toUInt64).toUInt8 == expected do
          throw (IO.userError s!"encode {i} byte {idx}")
    let short := evalSbpf { r with cuBudget := steps - 1 }
    unless short.vmTag == "fault:ExceededMaxInstructions" do
      throw (IO.userError s!"compute bound {i} {repr short}")
  IO.println "LeanSVM v3: 56 decisions, 56 encodings and 56 one-unit-short budgets agree"
