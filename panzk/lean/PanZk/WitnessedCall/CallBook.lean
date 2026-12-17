import PanZk.WitnessedCall.RecordBook
import PanZk.WitnessedCall.RequestRegions

/-! # `PanZk.WitnessedCall.CallBook` — one witnessed call as one `sem_vm` book

`callBook` runs, from one root call, both directions of a notarized session through the record
regions (`RecordBook`: `dir_root` 0, `kdf` 1, `rec_start` 2, `chunk` 3, `rec_end` 4) and the
request check against the call template's layout (`RequestRegions`: `str_scan_part` 6,
`str_scan_full` 7, `str_table` 8, `req_check` 9, `req_lits` 10, `req_runs` 11) with the value
commitment of its committed holes (`ValueCommit`: `val_commit` 12, `val_commit_block` 13). The
entry is `call_root` (5). Region ids equal their positions (the loader requires it); the response
checks of `certcall-response` follow from 14 once they exist.

## `call_root` on the call advice `arg0`

Cells `(respAdv, reqAdv)` and `(lay, 0)`: the root advice of each direction (`dir_root`'s
layout, `RecordBook`) and the layout cell of the request check (`RequestRegions`, "The layout in
the arena"). The root

* anchors the text regions' transition table at cell 0 (`str_table` at its row 0);
* opens the response (`dir_root` on `(respAdv, 0)`, ending with `close_notify`) and the request
  (`dir_root` on `(reqAdv, 1)`, which may end where its records end);
* checks the request against the layout (`req_check` on the request direction's stream base and
  `lay`), and that the request direction's stream length is the layout's request length
  (`(mem lay).2`), so the opened request is exactly the checked bytes;
* returns the hash record of `H(H(respRoot ‖ reqRoot) ‖ layoutDigest)`, where each direction's
  root is the book sponge's hash of the secret's commitment and the records' chain digest
  (`dir_root`) and `layoutDigest` the request layout's chain digest.

A verifier holding the notary's statement, the records and the call template recomputes all three
(the statement's `sats_commit` / `cats_commit`, the chain digests of the records, the template's
layout digest) and compares the settled root. -/

namespace PanZk.WitnessedCall.RecordBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.WitnessedCall.Text (TextIds ReqIds scanPartSrc scanFullSrc tableSrc checkSrcR litsSrc runsSrc
  commitSrc commitBlockSrc)

set_option autoImplicit false

def ridCall : Nat := 5

/-- The text and request regions' ids in the composed book. -/
def callTextIds : TextIds := { part := 6, full := 7, table := 8 }
def callReqIds : ReqIds := { text := callTextIds, check := 9, lits := 10, runs := 11, commit := 12 }

/-- The four words of the hash record at `p` (cells `p` and `p ^^^ 1`). -/
def readHash (p : V) : SP (List V) := do
  let tru ← onesW
  let (a, b) ← SP.consRead tru p
  let one ← kc 1
  let q ← SP.xor p one
  let (c, d) ← SP.consRead tru q
  return [a, b, c, d]

/-- `call_root` (region 5) on the call advice `arg0`. -/
def callRootSrc : SemSrc := SP.region ridCall "call_root" 1 do
  let a ← SP.arg0
  let tru ← onesW
  let z ← kc 0
  let (respAdv, reqAdv) ← SP.consRead tru a
  let a1 ← SP.addK a 1#64
  let (lay, _) ← SP.consRead tru a1
  -- the transition table, at its row 0
  let _ ← SP.callRow0 tru callTextIds.table z z [z]
  -- the two directions
  let rid ← kc ridRoot
  let one ← kc 1
  let respRoot ← SP.callC tru rid respAdv z []
  let reqRoot ← SP.callC tru rid reqAdv one []
  -- the request stream (its base and length from the request direction's advice) is the layout's
  let r7 ← SP.addK reqAdv 7#64
  let (_, base) ← SP.consRead tru r7
  let r8 ← SP.addK reqAdv 8#64
  let (slen, _) ← SP.consRead tru r8
  let (_, n) ← SP.consRead tru lay
  let lenBad ← neM slen n
  SP.trapIf lenBad
  let cid ← kc callReqIds.check
  let layRec ← SP.callC tru cid base lay [z]
  let hr ← readHash respRoot
  let hq ← readHash reqRoot
  let hl ← readHash layRec
  let (d0, d1, d2, d3) ← SP.hash64 tru (hr ++ hq)
  let (e0, e1, e2, e3) ← SP.hash64 tru ([d0, d1, d2, d3] ++ hl)
  SP.hashAlloc tru e0 e1 e2 e3

/-- **The book of one witnessed call.** -/
def callBook : SemBook :=
  { name := "witnessed_call", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := [rootSrc, kdfSrc, recStartSrc, chunkSrc, recEndSrc, callRootSrc,
      scanPartSrc callTextIds, scanFullSrc callTextIds, tableSrc callTextIds.table strScanStep,
      checkSrcR callReqIds, litsSrc callReqIds, runsSrc callReqIds, commitSrc 12, commitBlockSrc 13] }

#guard callBook.srcs.map SemSrc.regionId == List.range 14

/-- Write `witnessed_call.sembook` into `outDir`. -/
def emitCallBook (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  let bytes := encodeSemBook callBook
  IO.FS.writeBinFile s!"{outDir}/witnessed_call.sembook" bytes
  IO.println s!"SEMBOOK {outDir}/witnessed_call.sembook (regions={callBook.regions.length}, bytes={bytes.size})"
  for r in callBook.regions do
    IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, mulRows={r.circuit.mulRows.length}, effects={r.effects.length}"

end PanZk.WitnessedCall.RecordBook
