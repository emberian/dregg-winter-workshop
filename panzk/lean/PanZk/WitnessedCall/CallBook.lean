import PanZk.WitnessedCall.RecordBook
import PanZk.WitnessedCall.RequestRegions
import PanZk.WitnessedCall.ResponseJsonLength
import PanZk.WitnessedCall.ResponseJsonReveal
import PanZk.Zkvm.SemBookRow0

/-! # `PanZk.WitnessedCall.CallBook` — one witnessed call as one `sem_vm` book

`callBook` runs, from one root call, both directions of a notarized session through the record
regions (`RecordBook`: `dir_root` 0, `kdf` 1, `rec_start` 2, `chunk` 3, `rec_end` 4), the request
check against the call template's layout (`RequestRegions`: `str_scan_part` 6, `str_scan_full` 7,
`str_table` 8, `req_check` 9, `req_lits` 10, `req_runs` 11) with the value commitment of its
committed holes (`ValueCommit`: `val_commit` 12, `val_commit_block` 13), the event-stream response
check (`ResponseStream`, `callStreamIds`: `resp_check` 14 and its regions 15 .. 42, sharing the
string regions and the value commitment), `call_body` (43), and the response shapes: `shape_model`
(44, a model API's streamed messages response), `shape_json` (45, a response whose body is one
JSON document, as a tool answers, framed by chunks) and `shape_json_cl` (46, the same framed by
`Content-Length`), with their checks `resp_check_json` (47) and `resp_check_json_cl` (49), the body
`resp_body_json` (48) both share, `http_hdr_cl` (50) and `dec_run` (51), which share the HTTP, JSON
and lexer regions of the event-stream check, and the reveals of a JSON document at the paths its
template declares: `json_nth` (52), `json_key` (53), `json_path` (54), `path_digest` (55),
`json_reveals` (56) (`ResponsePath`, `ResponseJsonReveal`). The entry is
`call_root` (5), which anchors the two automata's tables and runs `call_body`; a run of calls
(`RunBook`) anchors the tables once and runs `call_body` once a call. Region ids equal their
positions (the loader requires it).

## `call_body` on the call advice `arg0`

Cells `(respAdv, reqAdv)`, `(lay, ra)`, `(pub, zs)`, `(form, 0)`: the root advice of each direction
(`dir_root`'s layout, `RecordBook`), the layout cell of the request check (`RequestRegions`, "The
layout in the arena"), the response check's advice and public cells (`ResponseStream.entryProg`),
a cell of 32 salt bytes for the shown values' commitments, and the response's shape. With the
tables anchored, it

* opens the response (`dir_root` on `(respAdv, 0)`, ending with `close_notify`) and the request
  (`dir_root` on `(reqAdv, 1)`, which may end where its records end);
* checks the request against the layout (`req_check` on the request direction's stream base and
  `lay`), and that the request direction's stream length is the layout's request length
  (`(mem lay).2`), so the opened request is exactly the checked bytes;
* requires that the response check's plaintext (`mem ra`) is the response direction's stream;
* runs the shape region `shape_model + form` (`form < 3`) on the call advice, which checks the
  response and returns the hash record of the response's part of the root;
* returns the hash record of `H(H(H(respRoot ‖ reqRoot) ‖ layoutDigest) ‖ shapeRoot)`, where each
  direction's root is the book sponge's hash of the secret's commitment and the records' chain
  digest (`dir_root`) and `layoutDigest` the request layout's chain digest.

## The shapes

* `shape_model` (form `0`): `resp_check` on `(ra, pub)`, commits each shown value (`val_commit`
  of the run the cell `pub + i` names, under the salt at `zs`, each run shorter than `2^40` bytes)
  and reads the committed text's four words (the cell `pub + 2` points to); its root is
  `H(H(vModel ‖ vStop) ‖ cText)`.
* `shape_json` (form `1`): `resp_check_json` on `(ra, pub)`, then `json_reveals` on `(pub, node)`
  carried `[canonical stream, zs]` (the document's node and canonical stream from the body
  advice's second cell; `pub` the reveal list, `0` for none); its root is
  `H(0⁴ ‖ H([1, 0, 0, 0] ‖ R))`, `R` the record `json_reveals` returns (four zero words when
  nothing is revealed). The four zero words are not a hash output unless the sponge has a
  preimage of zero, so no `shape_model` root is a `shape_json` root.
* `shape_json_cl` (form `2`): `resp_check_json_cl` on `(ra, pub)` (`ResponseJsonLength`: the
  response advice's third cell is `(body length, body advice)`), with `shape_json`'s root: the
  framing is the prover's to choose, and both establish the same `readResponse` of the plaintext.

A verifier holding the notary's statement, the records, the call template and the response's
shape with its revealed values recomputes all of them (the statement's `sats_commit` /
`cats_commit`, the chain digests of the records, the template's layout digest, the shape's root)
and compares the settled root (`CallHolds`). -/

namespace PanZk.WitnessedCall.RecordBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.WitnessedCall.Text (TextIds ReqIds scanPartSrc scanFullSrc tableSrc checkSrcR litsSrc runsSrc
  commitSrc commitBlockSrc)
open PanZk.WitnessedCall.Resp (StreamIds)

set_option autoImplicit false

def ridCall : Nat := 5
/-- `call_body`, after the response regions. -/
def ridBody : Nat := 43
/-- The shape regions, `shape_model + form` for `form < nShapes`. -/
def ridModel : Nat := 44
def ridJsonShape : Nat := 45
def ridJsonClShape : Nat := 46
def nShapes : Nat := 3
/-- The JSON-document response checks (chunked, `Content-Length`) and their body region. -/
def ridJsonEntry : Nat := 47
def ridJsonBody : Nat := 48
def ridJsonClEntry : Nat := 49
/-- `http_hdr_cl` and `dec_run`, the header lines of a response framed by `Content-Length`. -/
def ridHdrCl : Nat := 50
def ridDec : Nat := 51
/-- The reveals of a JSON document at declared paths. -/
def ridNth : Nat := 52
def ridKey : Nat := 53
def ridPath : Nat := 54
def ridDigest : Nat := 55
def ridReveals : Nat := 56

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

/-- `shape_model` (region 44) on the call advice `arg0`: the streamed messages response of a model
API. Runs `resp_check` on `(ra, pub)`, commits the shown model and stop reason (each run shorter
than `2^40` bytes) under the salt at `zs`, reads the committed text's words, and returns the hash
record of `H(H(vModel ‖ vStop) ‖ cText)`. -/
def shapeModelSrc : SemSrc := SP.region ridModel "shape_model" 1 do
  let a ← SP.arg0
  let tru ← onesW
  let z ← kc 0
  let a1 ← SP.addK a 1#64
  let (_, ra) ← SP.consRead tru a1
  let a2 ← SP.addK a 2#64
  let (pub, zs) ← SP.consRead tru a2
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
  SP.hashAlloc tru r0 r1 r2 r3

/-- A JSON-document shape `name` at region `id` on the call advice `arg0`: runs the response check
at `entryId` on `(ra, pub)`, then `json_reveals` on the reveal list `pub` and the document's node,
and returns the hash record of `H(0⁴ ‖ H([1, 0, 0, 0] ‖ R))`, `R` the reveals' record. -/
def shapeJsonSrcAt (id : Nat) (name : String) (entryId : Nat) : SemSrc := SP.region id name 1 do
  let a ← SP.arg0
  let tru ← onesW
  let z ← kc 0
  let a1 ← SP.addK a 1#64
  let (_, ra) ← SP.consRead tru a1
  let a2 ← SP.addK a 2#64
  let (pub, zs) ← SP.consRead tru a2
  let eid ← kc entryId
  let _ ← SP.callC tru eid ra pub []
  let ra2 ← SP.addK ra 2#64
  let (_, adv) ← SP.consRead tru ra2
  let adv1 ← SP.addK adv 1#64
  let (node, cb) ← SP.consRead tru adv1
  let rid ← kc ridReveals
  let rr ← SP.callC tru rid pub node [cb, zs]
  let hr ← readHash rr
  let one ← kc 1
  let (d0, d1, d2, d3) ← SP.hash64 tru ([one, z, z, z] ++ hr)
  let (r0, r1, r2, r3) ← SP.hash64 tru [z, z, z, z, d0, d1, d2, d3]
  SP.hashAlloc tru r0 r1 r2 r3

/-- `shape_json` (region 45): a response whose body is one JSON document, framed by chunks
(`resp_check_json`). -/
def shapeJsonSrc : SemSrc := shapeJsonSrcAt ridJsonShape "shape_json" ridJsonEntry

/-- `shape_json_cl` (region 46): a response whose body is one JSON document, framed by
`Content-Length` (`resp_check_json_cl`). -/
def shapeJsonClSrc : SemSrc := shapeJsonSrcAt ridJsonClShape "shape_json_cl" ridJsonClEntry

/-- `call_body` (region 43) on the call advice `arg0`: everything `call_root` does but anchor the
tables, so a run calls it once a call (`RunBook`). -/
def callBodySrc : SemSrc := SP.region ridBody "call_body" 1 do
  let a ← SP.arg0
  let tru ← onesW
  let z ← kc 0
  let (respAdv, reqAdv) ← SP.consRead tru a
  let a1 ← SP.addK a 1#64
  let (lay, ra) ← SP.consRead tru a1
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
  -- the response's shape: `shape_model + form`, `form < nShapes`
  let a3 ← SP.addK a 3#64
  let (form, _) ← SP.consRead tru a3
  let nsh ← kc nShapes
  let fOk ← SP.ltu form nsh
  let fNot ← notM fOk
  let fBad ← SP.and tru fNot
  SP.trapIf fBad
  let kb ← kc ridModel
  let sid ← SP.add kb form
  let shp ← SP.callC tru sid a z []
  -- the root
  let hs ← readHash shp
  let hr ← readHash respRoot
  let hq ← readHash reqRoot
  let hl ← readHash layRec
  let (d0, d1, d2, d3) ← SP.hash64 tru (hr ++ hq)
  let (e0, e1, e2, e3) ← SP.hash64 tru ([d0, d1, d2, d3] ++ hl)
  let (f0, f1, f2, f3) ← SP.hash64 tru ([e0, e1, e2, e3] ++ hs)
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

/-- The regions after `call_body`: the shapes and the JSON-document checks. -/
def callBookTail : List SemSrc :=
  [shapeModelSrc, shapeJsonSrc, shapeJsonClSrc, Resp.jsonEntrySrc ridJsonEntry callStreamIds ridJsonBody,
    Resp.jsonBodySrc ridJsonBody callStreamIds.js.val callStreamIds.lexId,
    Resp.jsonEntryClSrc ridJsonClEntry callStreamIds ridHdrCl ridJsonBody,
    Resp.hdrClSrc callTextIds ridDec ridHdrCl, Resp.decSrc ridDec,
    Resp.nthSrc ridNth, Resp.keyDynSrc callStreamIds.body.copy ridKey, Resp.pathSrc ridKey ridNth ridPath,
    Resp.digestSrc callStreamIds.commit ridDigest,
    Resp.revealsSrc ridPath ridDigest callStreamIds.commit ridReveals]

/-- **The book of one witnessed call.** -/
def callBook : SemBook :=
  { name := "witnessed_call", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := callBookHead ++ callStreamIds.srcs ++ [callBodySrc] ++ callBookTail }

#guard callBook.srcs.map SemSrc.regionId == List.range 57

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
