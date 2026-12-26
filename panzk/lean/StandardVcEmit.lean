import PanZk.Passkey.StandardVcEmit

namespace PanZk.Passkey.StandardVc

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall PanZk.Passkey.VcGadgets

/- The KB-JWT is a second signed JSON text. Its template fixes the audience,
nonce, issue time and header. Only the 43 base64url characters of sd_hash
are private. The holder MAC already reads the digest at R 40. Constrain
those words to this text's SHA-256 and remove them from the public tape. -/
private def kbShape : Shape := ⟨8, 24, 9, 0, 0⟩

private def kbSheet := [16, kbShape.W, kbShape.bw, 0, 0, 3, 1]

private def kbText (start : Nat) : G TextOut := do
  let h ← words 8 fun b i => [.row (SlabAndRow.eqLin (SlabLin.word (b + i))
    (PanZk.Passkey.Sha256Chain.h0L i))]
  let s := fun i => start + regionBase kbSheet i
  let t ← readText true kbShape (fun i => s (i+1)) (h + ·) true
  emit (litRows (at' t.msg 16) (start + ·) 16)
  let _ ← field sdJwtSize (at' t.P kbShape.W) (s 6)
  emit ((List.range 8).map fun i =>
    .row ⟨(SlabLin.word (t.e + i)).xor (SlabLin.word (R sdJwtSize 40 + i)),
      SlabLin.const 0xffffffff#64, SlabLin.zero⟩)
  pure t

def emitKeyBinding (dir : String) : IO Unit := do
  let z := sdJwtSize
  let (_, first, rows) := built z
  let (t, last, extra) := kbText first (first + kbSheet.sum)
  let cs := rows ++ extra
  let full := ofCons (vcTables z) (pubCount z) last cs
  let trade := tradeCircuit z full
  let sheet := (List.range kbSheet.sum).map (first + ·)
  let visible := trade.base.pubIoWords.filter (· < R z 40) ++ sheet
  let c := { trade with base := { trade.base with pubIoWords := visible } }
  let ins := List.range (pubCount z) ++ inputs z ++ sheet ++ t.inputs true kbShape
  let ds := c.schedule ins
  let sha := ArxCall.arx 32 Dsig.Curves.Sha256Arx.prog (group (cs.filterMap Con.sha?))
  unless c.runOkFast (arxFns [sha]) ins ds do
    throw (IO.userError "private key binding has an incomplete run order")
  IO.FS.writeBinFile s!"{dir}/vc_sdjwt_kb.slcl" (Dsig.Compiler.SlabCall.encode c)
  IO.FS.writeBinFile s!"{dir}/vc_sdjwt_kb.slrn" (encodeRun c ins.zipIdx ds)

end PanZk.Passkey.StandardVc

/-- `standard-vc-emit <dir>`: the SD-JWT and mDL credential circuits (`PanZk.Passkey.StandardVcEmit`). -/
def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: standard-vc-emit <dir>"; return 2
  IO.FS.createDirAll dir
  PanZk.Passkey.StandardVc.emit1 dir "vc_sdjwt" PanZk.Passkey.StandardVc.sdJwtSize
  PanZk.Passkey.StandardVc.emit1 dir "vc_mdl" PanZk.Passkey.StandardVc.mdlSize
  PanZk.Passkey.StandardVc.emitKeyBinding dir
  return 0
