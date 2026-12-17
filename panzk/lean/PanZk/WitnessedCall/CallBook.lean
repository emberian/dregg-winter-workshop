import PanZk.WitnessedCall.RecordBook
import PanZk.WitnessedCall.RequestRegions
import PanZk.Zkvm.SemBookRow0

/-! # `PanZk.WitnessedCall.CallBook` — one witnessed call as one `sem_vm` book

`callBook` runs, from one root call, both directions of a notarized session through the record
regions (`RecordBook`: `dir_root` 0, `kdf` 1, `rec_start` 2, `chunk` 3, `rec_end` 4) and the
request check against the call template's layout (`RequestRegions`: `str_scan_part` 6,
`str_scan_full` 7, `str_table` 8, `req_check` 9, `req_lits` 10, `req_runs` 11) with the value
commitment of its committed holes (`ValueCommit`: `val_commit` 12, `val_commit_block` 13). The
entry is `call_root` (5); the call itself is `call_body` (14). Region ids equal their positions
(the loader requires it).

## `call_root` and `call_body`

A book run makes at most one row-0 call to each region (the executor refuses a second one;
`PanZk.Zkvm.SemBookWP.row0Once`). So the row-0 calls of a call (`callAnchors`: the text regions'
transition table at cell 0, `str_table` at its row 0) are made by an entry and not by the call:
`call_root` makes them and calls `call_body` on `(arg0, 0)`, returning what it returns
(`callRoot_satisfies`, contract `entryC`); a run of calls (`Run.runBook`) makes them once in its own
entry and calls `call_body` once a call.

## `call_body` on the call advice `arg0`

Cells `(respAdv, reqAdv)` and `(lay, 0)`: the root advice of each direction (`dir_root`'s
layout, `RecordBook`) and the layout cell of the request check (`RequestRegions`, "The layout in
the arena"). The body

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

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall.Text (TextIds ReqIds scanPartSrc scanFullSrc tableSrc checkSrcR litsSrc runsSrc
  commitSrc commitBlockSrc)

set_option autoImplicit false

def ridCall : Nat := 5
def ridCallBody : Nat := 14

/-- The text and request regions' ids in the composed book. -/
def callTextIds : TextIds := { part := 6, full := 7, table := 8 }
def callReqIds : ReqIds := { text := callTextIds, check := 9, lits := 10, runs := 11, commit := 12 }

/-- The row-0 calls a call needs made once before it: the text regions' transition table at
`(0, 0)` carried `[0]`. -/
def callAnchors : List (Nat × BitVec 64) := [(callTextIds.table, 0#64)]

/-- The four words of the hash record at `p` (cells `p` and `p ^^^ 1`). -/
def readHash (p : V) : SP (List V) := do
  let tru ← onesW
  let (a, b) ← SP.consRead tru p
  let one ← kc 1
  let q ← SP.xor p one
  let (c, d) ← SP.consRead tru q
  return [a, b, c, d]

/-- `call_body` (region 14) on the call advice `arg0`. -/
def callBodySrc : SemSrc := SP.region ridCallBody "call_body" 1 do
  let a ← SP.arg0
  let tru ← onesW
  let z ← kc 0
  let (respAdv, reqAdv) ← SP.consRead tru a
  let a1 ← SP.addK a 1#64
  let (lay, _) ← SP.consRead tru a1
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

/-! ## The entry -/

/-- Pin row 0 of each region `t` at `(0, 0)` with the carried word `b`. -/
def anchorAll : List (Nat × BitVec 64) → SemM Unit
  | [] => pure ()
  | (t, b) :: rest => do
    let z ← constW 0#64
    let bw ← constW b
    let _ ← callRow0W t z z [bw]
    anchorAll rest

/-- An entry: the row-0 calls `anchors`, then the region `bodyId` on `(arg0, 0)`, whose returned
word it returns. -/
def entryProg (bodyId : Nat) (anchors : List (Nat × BitVec 64)) : SemM (W .u64) := do
  anchorAll anchors
  let a0 ← arg0W
  let z ← constW 0#64
  let b ← constW (BitVec.ofNat 64 bodyId)
  callW b a0 z []

/-- `call_root` (region 5), the entry of one call. -/
def callRootSrc : SemSrc := SemM.region ridCall "call_root" 1 (entryProg ridCallBody callAnchors)

/-- **The book of one witnessed call.** -/
def callBook : SemBook :=
  { name := "witnessed_call", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := [rootSrc, kdfSrc, recStartSrc, chunkSrc, recEndSrc, callRootSrc,
      scanPartSrc callTextIds, scanFullSrc callTextIds, tableSrc callTextIds.table strScanStep,
      checkSrcR callReqIds, litsSrc callReqIds, runsSrc callReqIds, commitSrc 12, commitBlockSrc 13,
      callBodySrc] }

#guard callBook.srcs.map SemSrc.regionId == List.range 15

/-! ## The entry's contract -/

/-- The contract of an entry over its body's contract `Body`: the record it returns is one a
status-0 run of the body on `(arg0, 0)`, nothing carried, returned. -/
def entryC (Body : RegionContract) : RegionContract := fun mem a0 _ _ ret => Body mem a0 0#64 [] ret

theorem ofNat_toNat_lt (k : Nat) (h : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The anchors' pins, of which the contracts use nothing. -/
theorem bwp_anchorAll {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64} :
    ∀ (ts : List (Nat × BitVec 64)) {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt},
      SemBWP mem sponge CallOk V g gVal n es (anchorAll ts) (fun _ _ _ => True)
  | [], _, _, _, _ => by
    simp only [anchorAll]
    exact SemBWP.pure (fun _ _ _ => trivial)
  | (t, b) :: rest, g, gVal, n, es => by
    simp only [anchorAll]
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro z n1 _ _ ⟨hn1, hz, _, _⟩
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro bw n2 _ _ ⟨hn2, hbw, _, _⟩
    refine (bwp_callRow0W (by omega) (by omega) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      omega)).step ?_
    intro _ n3 _ _ _
    exact bwp_anchorAll rest

/-- **An entry satisfies `entryC`** of its body's contract, in any book whose table gives `rid`
that contract. -/
theorem entry_satisfies (book : SemBook) (sponge : SpongeRel) (C : BookContracts book)
    (rid bodyId : Nat) (anchors : List (Nat × BitVec 64)) (hb : bodyId < 2 ^ 64)
    (hC : C rid = entryC (C bodyId)) :
    RegionSatisfiesContract book sponge C (SemM.region rid "call_root" 1 (entryProg bodyId anchors)) := by
  refine regionSatisfiesContract_of_bwp0 book sponge C rid "call_root" 1 (entryProg bodyId anchors) ?_
  intro mem a0 a1 V es₁ h0 h1
  simp only [entryProg, arg0W]
  refine (bwp_anchorAll anchors).step ?_
  intro _ m0 _ hm0 _
  rw [sem_pure_bind]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n1 _ _ ⟨hn1, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro b n2 _ _ ⟨hn2, hbid, _, hbv⟩
  refine (bwp_callW (by omega) (by show 0 < n2; omega) (by omega) (by intro w hw; simp at hw)).weaken ?_
  intro ret n3 _ _ ⟨_, _, hretT, _⟩
  rw [hC]
  have hrest := (hretT rfl) rfl
  have e : (V b.id).toNat = bodyId := by rw [hbv]; exact ofNat_toNat_lt bodyId hb
  simp only [e, List.map_nil] at hrest
  show C bodyId mem a0 0#64 [] (V ret.id)
  rw [← h0, ← hzv]
  exact hrest

/-- **`call_root` satisfies `entryC`** of `call_body`'s contract. -/
theorem callRoot_satisfies (book : SemBook) (sponge : SpongeRel) (C : BookContracts book)
    (hC : C ridCall = entryC (C ridCallBody)) :
    RegionSatisfiesContract book sponge C callRootSrc :=
  entry_satisfies book sponge C ridCall ridCallBody callAnchors (by decide) hC

/-- Write `witnessed_call.sembook` into `outDir` once the book passes `checkBookAnchors` and
`row0Once` at `call_root`, and print each region's size. -/
def emitCallBook (outDir : String) : IO Unit := do
  unless checkBookAnchors callBook ridCall && row0Once callBook ridCall do
    throw (IO.userError "witnessed_call: checkBookAnchors or row0Once fails at call_root")
  IO.FS.createDirAll outDir
  let bytes := encodeSemBook callBook
  IO.FS.writeBinFile s!"{outDir}/witnessed_call.sembook" bytes
  IO.println s!"SEMBOOK {outDir}/witnessed_call.sembook (regions={callBook.regions.length}, bytes={bytes.size})"
  for r in callBook.regions do
    IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, mulRows={r.circuit.mulRows.length}, effects={r.effects.length}"

end PanZk.WitnessedCall.RecordBook

#assert_std_axioms PanZk.WitnessedCall.RecordBook.entry_satisfies PanZk.WitnessedCall.RecordBook.callRoot_satisfies
