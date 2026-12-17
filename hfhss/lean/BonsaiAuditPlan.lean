import Hfhss.BonsaiPolicy

/-!
# Verifier-side audit plan for 64 Bonsai layer roots

`lake exe bonsai-audit-plan MANIFEST > private.plan`, run by the verifier. `MANIFEST` lists the 64
previously authenticated provider roots in order, one lowercase 32-byte hex root per line. After
reading the whole manifest the verifier draws a private 128-bit rank for each root and two offsets
`a b : Slot`, sorts the roots by rank, and assigns the row at sorted position `i` the layers
`Hfhss.BonsaiPolicy.schedule i a b`. Each output line is `input-index root layer extra`.

The plan must be held independently of the provider: replacing it changes the test, and a failed
challenge is not redrawn. `dreggference-node`'s `sparse_audit` example executes such a plan and
checks each opening against the plan's root.
-/
open Hfhss.BonsaiPolicy

def main (args : List String) : IO Unit := do
  let [manifest] := args | throw <| IO.userError "expected manifest path"
  let roots := (← IO.FS.readFile manifest).trimAscii.toString.splitOn "\n"
  unless roots.length == 64 && roots.all (fun r => r.length == 64 &&
    r.toList.all (fun c => "0123456789abcdef".toList.contains c)) do
    throw <| IO.userError "need 64 lowercase 32-byte hex roots"
  let bytes ← IO.FS.withFile "/dev/urandom" .read fun h => h.read 1026
  unless bytes.size == 1026 do throw <| IO.userError "short entropy read"
  let ranked := roots.zipIdx.map fun (root,i) =>
    let key := (bytes.extract (16*i) (16*i+16)).data.toList.foldl
      (fun (n : Nat) c => 256*n + c.toNat) 0
    (key,i,root)
  let a : Slot := ⟨bytes[1024]!.toNat % 64, by omega⟩
  let b : Slot := ⟨bytes[1025]!.toNat % 64, by omega⟩
  for ((_,i,root),row) in (ranked.mergeSort fun x y => x.1 ≤ y.1).zipIdx do
    if h : row < 64 then
      let (layer,extra) := schedule ⟨row,h⟩ a b
      IO.println s!"{i} {root} {layer.val} {extra.val}"
    else throw <| IO.userError "invalid schedule"
