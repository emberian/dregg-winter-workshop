import PanZk.WitnessedCall.RecordBook
import PanZk.WitnessedCall.RequestRegions
import PanZk.WitnessedCall.ResponseStream
import PanZk.Zkvm.SemBookRow0

/-! # `PanZk.WitnessedCall.CallBook` — one witnessed call as one `sem_vm` book

`callBook` runs, from one root call, both directions of a notarized session through the record
regions (`RecordBook`: `dir_root` 0, `kdf` 1, `rec_start` 2, `chunk` 3, `rec_end` 4), the request
check against the call template's layout (`RequestRegions`: `str_scan_part` 6, `str_scan_full` 7,
`str_table` 8, `req_check` 9, `req_lits` 10, `req_runs` 11) with the value commitment of its
committed holes (`ValueCommit`: `val_commit` 12, `val_commit_block` 13), and the response check
(`ResponseStream`, `callStreamIds`: `resp_check` 14 and its regions 15 .. 40, sharing the string
regions and the value commitment), and `call_body` (41). The entry is `call_root` (5), which anchors
the two automata's tables and runs `call_body`; a run of calls (`RunBook`) anchors the tables once
and runs `call_body` once a call. Region ids equal their positions (the loader requires it).

## `call_body` on the call advice `arg0`

Cells `(respAdv, reqAdv)`, `(lay, ra)`, `(pub, zs)`: the root advice of each direction
(`dir_root`'s layout, `RecordBook`), the layout cell of the request check (`RequestRegions`, "The
layout in the arena"), the response check's advice and public cells (`ResponseStream.entryProg`),
and a cell of 32 salt bytes for the shown values' commitments. With the tables anchored, it

* opens the response (`dir_root` on `(respAdv, 0)`, ending with `close_notify`) and the request
  (`dir_root` on `(reqAdv, 1)`, which may end where its records end);
* checks the request against the layout (`req_check` on the request direction's stream base and
  `lay`), and that the request direction's stream length is the layout's request length
  (`(mem lay).2`), so the opened request is exactly the checked bytes;
* checks the response (`resp_check` on `(ra, pub)`), with the response check's plaintext the
  response direction's stream (`mem ra` is its base and length);
* commits each shown value (`val_commit` of the run the cell `pub + i` names, under the salt at
  `zs`, each run shorter than `2^40` bytes) and reads the committed text's four words (the cell
  `pub + 2` points to);
* returns the hash record of `H(H(H(respRoot ‖ reqRoot) ‖ layoutDigest) ‖ H(H(vModel ‖ vStop) ‖ cText))`,
  where each direction's root is the book sponge's hash of the secret's commitment and the
  records' chain digest (`dir_root`) and `layoutDigest` the request layout's chain digest.

A verifier holding the notary's statement, the records, the call template and the revealed values
recomputes all of them (the statement's `sats_commit` / `cats_commit`, the chain digests of the
records, the template's layout digest, the value commitments of the shown values under the zero
salt, the committed text's commitment) and compares the settled root (`CallHolds`). -/

namespace PanZk.WitnessedCall.RecordBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.WitnessedCall.Text (TextIds ReqIds scanPartSrc scanFullSrc tableSrc checkSrcR litsSrc runsSrc
  commitSrc commitBlockSrc)
open PanZk.WitnessedCall.Resp (StreamIds)

set_option autoImplicit false

def ridCall : Nat := 5
/-- `call_body`, after the response regions. -/
def ridBody : Nat := 41

/-- The text and request regions' ids in the composed book. -/
def callTextIds : TextIds := { part := 6, full := 7, table := 8 }
def callReqIds : ReqIds := { text := callTextIds, check := 9, lits := 10, runs := 11, commit := 12 }

/-- The response regions' ids in the composed book: from 14, the string regions and the value
commitment shared with the request check. -/
def callStreamIds : StreamIds := { tx := callTextIds, commit := 12, base := 14 }

/-- The four words of the hash record at `p` (cells `p` and `p ^^^ 1`). -/
def readHash (p : V) : SP (List V) := do
  let tru ← onesW
  let (a, b) ← SP.consRead tru p
  let one ← kc 1
  let q ← SP.xor p one
  let (c, d) ← SP.consRead tru q
  return [a, b, c, d]

/-- `call_body` (region 41) on the call advice `arg0`: everything `call_root` does but anchor the
tables, so a run calls it once a call (`RunBook`). -/
def callBodySrc : SemSrc := SP.region ridBody "call_body" 1 do
  let a ← SP.arg0
  let tru ← onesW
  let z ← kc 0
  let (respAdv, reqAdv) ← SP.consRead tru a
  let a1 ← SP.addK a 1#64
  let (lay, ra) ← SP.consRead tru a1
  let a2 ← SP.addK a 2#64
  let (pub, zs) ← SP.consRead tru a2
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
  -- the response check reads the response stream (its base and length from the direction's advice)
  let s7 ← SP.addK respAdv 7#64
  let (_, rbase) ← SP.consRead tru s7
  let s8 ← SP.addK respAdv 8#64
  let (rlen, _) ← SP.consRead tru s8
  let (pt, plen) ← SP.consRead tru ra
  let ptBad ← neM pt rbase
  SP.trapIf ptBad
  let plBad ← neM plen rlen
  SP.trapIf plBad
  let eid ← kc callStreamIds.entry
  let _ ← SP.callC tru eid ra pub []
  -- the public cells: the shown values' commitments, the committed text's words
  let (v0, l0) ← SP.consRead tru pub
  let pub1 ← SP.addK pub 1#64
  let (v1, l1) ← SP.consRead tru pub1
  let pub2 ← SP.addK pub 2#64
  let (cw, _) ← SP.consRead tru pub2
  let lim ← kc (2 ^ 40)
  let ok0 ← SP.ltu l0 lim
  let bad0 ← notM ok0
  SP.trapIf bad0
  let ok1 ← SP.ltu l1 lim
  let bad1 ← notM ok1
  SP.trapIf bad1
  let vid ← kc callStreamIds.commit
  let m0 ← SP.callC tru vid v0 l0 [z, zs]
  let m1 ← SP.callC tru vid v1 l1 [z, zs]
  let (t0, t1) ← SP.consRead tru cw
  let cw1 ← SP.addK cw 1#64
  let (t2, t3) ← SP.consRead tru cw1
  let hm0 ← readHash m0
  let hm1 ← readHash m1
  let (g0, g1, g2, g3) ← SP.hash64 tru (hm0 ++ hm1)
  let (r0, r1, r2, r3) ← SP.hash64 tru [g0, g1, g2, g3, t0, t1, t2, t3]
  -- the root
  let hr ← readHash respRoot
  let hq ← readHash reqRoot
  let hl ← readHash layRec
  let (d0, d1, d2, d3) ← SP.hash64 tru (hr ++ hq)
  let (e0, e1, e2, e3) ← SP.hash64 tru ([d0, d1, d2, d3] ++ hl)
  let (f0, f1, f2, f3) ← SP.hash64 tru [e0, e1, e2, e3, r0, r1, r2, r3]
  SP.hashAlloc tru f0 f1 f2 f3

/-- `call_root` (region 5, the entry) on the call advice `arg0`: anchors the string automaton's
table at cell 0 and the response automaton's at cell `4096` (each table region at its row 0, which
must be the region's first activation in a run of the book), then runs `call_body` on the advice
and returns its record. -/
def callRootSrc : SemSrc := SP.region ridCall "call_root" 1 do
  let a ← SP.arg0
  let tru ← onesW
  let z ← kc 0
  let t2 ← kc 4096
  let _ ← SP.callRow0 tru callTextIds.table z z [z]
  let _ ← SP.callRow0 tru callStreamIds.table2 z z [t2]
  let bid ← kc ridBody
  SP.callC tru bid a z []

/-- The regions before the response check. -/
def callBookHead : List SemSrc :=
  [rootSrc, kdfSrc, recStartSrc, chunkSrc, recEndSrc, callRootSrc,
    scanPartSrc callTextIds, scanFullSrc callTextIds, tableSrc callTextIds.table strScanStep,
    checkSrcR callReqIds, litsSrc callReqIds, runsSrc callReqIds, commitSrc 12, commitBlockSrc 13]

/-- **The book of one witnessed call.** -/
def callBook : SemBook :=
  { name := "witnessed_call", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := callBookHead ++ callStreamIds.srcs ++ [callBodySrc] }

#guard callBook.srcs.map SemSrc.regionId == List.range 42

/-- Write `witnessed_call.sembook` into `outDir` once the book passes `checkBookAnchors` and
`row0Once` at `call_root` (`CallBookFacts.callBook_anchors` proves the first), and print each
region's size. -/
def emitCallBook (outDir : String) : IO Unit := do
  unless PanZk.Zkvm.SemBookWP.checkBookAnchors callBook ridCall && PanZk.Zkvm.SemBookWP.row0Once callBook ridCall do
    throw (IO.userError "witnessed_call: checkBookAnchors or row0Once fails at call_root")
  IO.FS.createDirAll outDir
  let bytes := encodeSemBook callBook
  IO.FS.writeBinFile s!"{outDir}/witnessed_call.sembook" bytes
  IO.println s!"SEMBOOK {outDir}/witnessed_call.sembook (regions={callBook.regions.length}, bytes={bytes.size})"
  for r in callBook.regions do
    IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, mulRows={r.circuit.mulRows.length}, effects={r.effects.length}"

end PanZk.WitnessedCall.RecordBook
