import PanZk.WitnessedCall.ResponseHttp

/-! # `PanZk.WitnessedCall.ResponseStream` — the book of a streamed messages response

One book (`Stream.book`, emitted as `witnessed_call_response_stream.sembook`) for the reveals wanted of a streamed messages-API response: `model` (the first event
with `message.model`) and `stop_reason` (the first event with `delta.stop_reason`) shown, the
answer (the `delta.text` of the events, concatenated) committed. Region ids are positions in the
book; a book that composes these regions with others assigns its own. -/

namespace PanZk.WitnessedCall.Resp

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text

set_option autoImplicit false


namespace Stream

def kMessage : Bytes := ascii "message"
def kModel : Bytes := ascii "model"
def kDelta : Bytes := ascii "delta"
def kStop : Bytes := ascii "stop_reason"
def kText : Bytes := ascii "text"

def tx : TextIds := { part := 1, full := 2, table := 3 }
def js : JsonIds := { val := 5, kind := 6, tail := 13, members := 14 }
def ids : BodyIds := { sse := 15, copy := 16, commit := 17 }

def fkModel : List (Nat × Bytes) := [(19, kMessage), (20, kModel)]
def fkStop : List (Nat × Bytes) := [(22, kDelta), (23, kStop)]
def fkText : List (Nat × Bytes) := [(25, kDelta), (26, kText)]

/-- `model` and `stop_reason` shown, the answer's text committed. -/
def revs : List Rev := [.first 21 fkModel, .first 24 fkStop, .text 27 fkText]

/-- The second automaton's table lies at this cell; the string automaton's at cell `0`. -/
def table2Base : BitVec 64 := 4096#64

def hexId : Nat := 29
def hdrId : Nat := 30
def chunkId : Nat := 31

/-- `HTTP/1.1 200 `. -/
def statusBytes : List Nat := [72, 84, 84, 80, 47, 49, 46, 49, 32, 50, 48, 48, 32]

theorem statusBytes_eq : ascii "HTTP/1.1 200 " = statusBytes := by decide +kernel

/-- `resp_check` (0, the entry) on `(ra, pub)`. The advice `ra`: `(plaintext cell, plaintext
length)`, `(reason length, header list cell)`, `(chunk list cell, body advice cell)`. Certifies
both tables, reads the status line `HTTP/1.1 200 ` with a printable reason, the header lines
(`http_hdr`), the chunks into the body stream the body advice names, from its offset `0`
(`http_chunk`), requires that they end where the plaintext ends, and checks the body and its
reveals (`resp_body`). -/
def entryProg : SemM (W .u64) := do
  let ra ← arg0W
  let pub ← arg1W
  let z ← constW 0#64
  let tb2 ← constW table2Base
  let _ ← callRow0W 3 z z [z]
  let _ ← callRow0W 4 z z [tb2]
  let a0 ← consReadW ra.toConsPtr
  let ra1 ← addKW ra 1#64
  let a1 ← consReadW ra1.toConsPtr
  let ra2 ← addKW ra 2#64
  let a2 ← consReadW ra2.toConsPtr
  let l ← constW limit
  requireLtW a1.1 l
  let okSt ← mW a0.1 z statusBytes
  requireW okSt
  let k13 ← constW 13#64
  let okR ← scanOkW tx a0.1 z k13 a1.1 14
  requireW okR
  let p1 ← addW k13 a1.1
  let okC ← mW a0.1 p1 [13, 10]
  requireW okC
  let p2 ← addKW p1 2#64
  let hid ← constW (BitVec.ofNat 64 hdrId)
  let hend ← callW hid a1.2 p2 [a0.1, z, tb2, z]
  let b0 ← consReadW a2.2.toConsPtr
  let cl1 ← addKW a2.1 1#64
  let cb ← consReadW cl1.toConsPtr
  requireEqW cb.2 z
  let cid ← constW (BitVec.ofNat 64 chunkId)
  let cend ← callW cid a2.1 hend [a0.1, b0.1, tb2, b0.2]
  requireEqW cend a0.2
  let bid ← constW 28#64
  let _ ← callW bid a2.2 pub [z, tb2]
  pure z

def entrySrc : SemSrc := SemM.region 0 "resp_check" 1 entryProg

def book : SemBook :=
  { name := "witnessed_call_response_stream", hashKind := .turboShake12, rootMode := .retWord,
    srcs := [entrySrc, scanPartSrc tx, scanFullSrc tx, tableSrc 3 strScanStep, tableSrc 4 respStep,
      valSrc js, nullSrc js, trueSrc js, falseSrc js, numSrc tx js, strSrc tx js, arrSrc js, objSrc js,
      tailSrc js, membersSrc tx js, sseSrc tx js 15, copySrc 16, commitSrc 17, commitBlockSrc 18,
      findSrc 19 kMessage, findSrc 20 kModel, firstSrc 21 16 fkModel,
      findSrc 22 kDelta, findSrc 23 kStop, firstSrc 24 16 fkStop,
      findSrc 25 kDelta, findSrc 26 kText, textSrc 27 16 fkText, bodySrc 28 ids revs,
      hexSrc hexId, hdrSrc tx hdrId, chunkSrc tx hexId 16 chunkId] }

/-- What a run of the entry establishes: the plaintext at the advice is one whole HTTP/1.1
response with status 200 that `readResponse` reads, its body's view is an array of values, and
every reveal holds of it with the cells at `pub`. -/
def entryC : RegionContract
  | mem, ra, pub, [], _ => ∃ (resp : HttpResponse) (xs : JList),
      readResponse (streamBytes mem (mem ra).1 0 (mem ra).2.toNat) = some resp ∧ resp.status = 200 ∧
      xs.NumsOk ∧ responseView .eventStream resp.body = some (.arr xs) ∧
      RevsOk mem xs (mem (ra + 2#64)).2 pub 0 revs
  | _, _, _, _, _ => True

def contracts : BookContracts book
  | 0 => entryC | 1 => partC | 2 => fullC | 3 => tableC strScanStep | 4 => tableC respStep
  | 5 => valC | 6 => valC | 7 => valC | 8 => valC | 9 => valC | 10 => valC | 11 => valC | 12 => valC
  | 13 => tailC | 14 => membersC | 15 => sseC | 16 => copyC | 17 => commitC | 18 => commitBlockC
  | 19 => findC kMessage | 20 => findC kModel | 21 => firstC (keyPath fkModel)
  | 22 => findC kDelta | 23 => findC kStop | 24 => firstC (keyPath fkStop)
  | 25 => findC kDelta | 26 => findC kText | 27 => textC (keyPath fkText)
  | 28 => bodyC revs | 29 => hexC | 30 => hdrC | 31 => chunkC
  | _ => fun _ _ _ _ _ => True

theorem tx_small : tx.Small := ⟨by decide, by decide, by decide⟩
theorem tx_agrees : tx.Agrees contracts := ⟨rfl, rfl, rfl⟩
theorem js_small : js.Small := ⟨by decide, by decide, by decide, by decide⟩
theorem js_agrees : js.Agrees contracts :=
  ⟨rfl, fun i hi => by
    match i, hi with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl,
    rfl, rfl⟩

theorem keys_ok : ∀ k ∈ [kMessage, kModel, kDelta, kStop, kText],
    ConstOk false (esc k) ∧ (esc k).length < 2 ^ 32 := by decide +kernel

set_option maxRecDepth 8000 in
theorem entry_satisfies (sponge : SpongeRel) : RegionSatisfiesContract book sponge contracts entrySrc := by
  unfold entrySrc
  refine regionSatisfiesContract_of_bwp0 book sponge contracts 0 "resp_check" 1 entryProg ?_
  intro mem a0 a1 V es₁ h0 h1
  simp only [entryProg, arg0W, arg1W]
  rw [sem_pure_bind, sem_pure_bind]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n1 _ _ ⟨hn1, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro tb2 n2 _ _ ⟨hn2, htb2, _, htb2v⟩
  refine (bwp_callRow0W (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; omega)).step ?_
  intro _ n3 _ _ ⟨hn3, _, htT, _⟩
  refine (bwp_callRow0W (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; omega)).step ?_
  intro _ n4 _ _ ⟨hn4, _, htT2, _⟩
  have htab : TableOk mem 0#64 := by
    have h3 := htT rfl rfl
    simp only [show (BitVec.ofNat 64 3).toNat = 3 from rfl, contracts, List.map_cons, List.map_nil,
      hzv] at h3
    exact table_of_row0 mem strScanStep _ _ _ h3
  have htab2 : TableFor respStep mem table2Base := by
    have h4 := htT2 rfl rfl
    simp only [show (BitVec.ofNat 64 4).toNat = 4 from rfl, contracts, List.map_cons, List.map_nil, hzv,
      htb2v] at h4
    exact table_of_row0 mem respStep _ _ _ h4
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro c0 n5 _ _ ⟨hn5, hc00, hc01, hc0T, _⟩
  obtain ⟨hc00v, hc01v⟩ := hc0T rfl
  change V c0.1.id = (mem (V 0)).1 at hc00v
  change V c0.2.id = (mem (V 0)).2 at hc01v
  refine (SemBWP.of_semWP (wp_addKW (by show 0 < _; omega))).step ?_
  intro r1 n6 _ _ ⟨hn6, hr1, _, hr1v⟩
  refine (bwp_consReadW (p := r1.toConsPtr) (by exact hr1)).step ?_
  intro c1 n7 _ _ ⟨hn7, hc10, hc11, hc1T, _⟩
  obtain ⟨hc10v, hc11v⟩ := hc1T rfl
  change V c1.1.id = (mem (V r1.id)).1 at hc10v
  change V c1.2.id = (mem (V r1.id)).2 at hc11v
  refine (SemBWP.of_semWP (wp_addKW (by show 0 < _; omega))).step ?_
  intro r2 n8 _ _ ⟨hn8, hr2, _, hr2v⟩
  refine (bwp_consReadW (p := r2.toConsPtr) (by exact hr2)).step ?_
  intro c2 n9 _ _ ⟨hn9, hc20, hc21, hc2T, _⟩
  obtain ⟨hc20v, hc21v⟩ := hc2T rfl
  change V c2.1.id = (mem (V r2.id)).1 at hc20v
  change V c2.2.id = (mem (V r2.id)).2 at hc21v
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n10 _ _ ⟨hn10, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n11 _ _ ⟨hn11, _, hrllt⟩
  refine (bwp_mW statusBytes (by omega) (by omega) (by decide) (by rw [hzv]; decide)).step ?_
  intro okSt n12 _ _ ⟨hn12, hokSt, hokStv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n13 _ _ ⟨hn13, _, hreqSt⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k13 n14 _ _ ⟨hn14, hk13, _, hk13v⟩
  refine (bwp_scanOkW tx (by decide) rfl strScanStep strScanStep_lt 14 (by decide) (by omega)
    (by omega) (by omega) (by omega) (by rw [hzv]; exact htab)).step ?_
  intro okR n15 _ _ ⟨hn15, hokR, hokRv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n16 _ _ ⟨hn16, _, hreqR⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro p1 n17 _ _ ⟨hn17, hp1, _, hp1v⟩
  refine (bwp_mW' [13, 10] (by omega) (by omega) (by decide)).step ?_
  intro okC n18 _ _ ⟨hn18, hokC, hokCv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n19 _ _ ⟨hn19, _, hreqC⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p2 n20 _ _ ⟨hn20, hp2, _, hp2v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro hid n21 _ _ ⟨hn21, hhid, _, hhidv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro hend n22 _ _ ⟨hn22, hhend, hhT, _⟩
  refine (bwp_consReadW (p := c2.2.toConsPtr) (by show c2.2.id < _; omega)).step ?_
  intro b0 n23 _ _ ⟨hn23, hb00, hb01, hb0T, _⟩
  obtain ⟨hb00v, hb01v⟩ := hb0T rfl
  change V b0.1.id = (mem (V c2.2.id)).1 at hb00v
  change V b0.2.id = (mem (V c2.2.id)).2 at hb01v
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro cl1 n24 _ _ ⟨hn24, hcl1, _, hcl1v⟩
  refine (bwp_consReadW (p := cl1.toConsPtr) (by exact hcl1)).step ?_
  intro cb n25 _ _ ⟨hn25, hcb0, hcb1, hcbT, _⟩
  obtain ⟨_, hcb1v⟩ := hcbT rfl
  change V cb.2.id = (mem (V cl1.id)).2 at hcb1v
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n26 _ _ ⟨hn26, _, hcb0eq⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cid n27 _ _ ⟨hn27, hcid, _, hcidv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro cend n28 _ _ ⟨hn28, hcend, hcT, _⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n29 _ _ ⟨hn29, _, hcendeq⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro bid n30 _ _ ⟨hn30, hbid, _, hbidv⟩
  refine (bwp_callW (by omega) (by omega) (by dsimp only; omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega)).step ?_
  intro _ n31 _ _ ⟨hn31, _, hbT, _⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  -- the contract
  simp only [contracts, entryC]
  simp only [h0] at hc00v hc01v hr1v hr2v
  rw [hr1v] at hc10v hc11v
  rw [hr2v] at hc20v hc21v
  rw [hc21v] at hb00v hb01v
  rw [hcl1v, hc20v] at hcb1v
  obtain ⟨PB, hPB⟩ : ∃ PB, PB = (mem a0).1 := ⟨_, rfl⟩
  obtain ⟨RL, hRL⟩ : ∃ RL, RL = (mem (a0 + 1#64)).1.toNat := ⟨_, rfl⟩
  have hrl : RL < 2 ^ 60 := by
    have := hrllt rfl; rwa [hc10v, hlv, limit_toNat, ← hRL] at this
  -- the status line
  have hst : streamBytes mem PB 0 13 = statusBytes := by
    have h := hreqSt rfl; rw [hokStv, hc00v, hzv, ← hPB] at h; exact of_decide_eq_true h
  have hk13N : (V k13.id).toNat = 13 := by rw [hk13v]; rfl
  obtain ⟨R, hRdef⟩ : ∃ R, R = streamBytes mem PB 13 RL := ⟨_, rfl⟩
  have hR : R.all isPrint = true := by
    have h := hreqR rfl
    rw [hokRv (by rw [hc10v]; omega), hc00v, hk13N, hc10v, ← hPB, ← hRL, ← hRdef] at h
    have h14 := (strScan_header_iff R).mp (of_decide_eq_true h)
    rw [List.all_eq_true]; intro x hx; have := h14 x hx; simp [isPrint]; omega
  have hp1N : (V p1.id).toNat = 13 + RL := by
    rw [hp1v, toNat_add_lt _ _ (by rw [hk13N, hc10v]; omega), hk13N, hc10v, ← hRL]
  have hcr : streamBytes mem PB (13 + RL) 2 = [13, 10] := by
    have h := hreqC rfl
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hokCv
    rw [hokCv (by omega), hc00v, hp1N, ← hPB] at h; exact of_decide_eq_true h
  have hp2N : (V p2.id).toNat = 15 + RL := by
    rw [hp2v, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, toNat_addK _ 2 (by omega), hp1N]
    omega
  -- the header lines
  have hh := hhT rfl rfl
  simp only [hhidv, show (BitVec.ofNat 64 hdrId).toNat = 30 from rfl, contracts, hdrC, List.map_cons,
    List.map_nil, hc00v, hzv, htb2v, hc11v] at hh
  obtain ⟨hs, hhs, hle1, hlt1, hb1, hfcl, hfte⟩ := hh htab htab2
  obtain ⟨te, hte, hch⟩ := hfte trivial
  rw [hp2N] at hle1
  rw [hp2N, ← hPB] at hb1
  -- the chunks
  have hcb0 : (mem ((mem (a0 + 2#64)).1 + 1#64)).2 = 0#64 := by rw [← hcb1v, hcb0eq rfl, hzv]
  have hc := hcT rfl rfl
  simp only [hcidv, show (BitVec.ofNat 64 chunkId).toNat = 31 from rfl, contracts, chunkC, List.map_cons,
    List.map_nil, hc00v, hb00v, hb01v, htb2v, hc20v] at hc
  obtain ⟨cs, zl, hcs, hz13, hz0, hle2, hlt2, hb2, _, hbb⟩ := hc htab2
  rw [hcb0, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero] at hbb
  rw [← hPB] at hb2
  have hNe : V cend.id = (mem a0).2 := by rw [hcendeq rfl, hc01v]
  rw [hNe] at hle2 hb2
  -- the plaintext
  have hplain : streamBytes mem PB 0 (mem a0).2.toNat =
      ascii "HTTP/1.1 200 " ++ R ++ [13, 10] ++ hs.flatMap headerLine ++ [13, 10] ++
        (cs.flatMap chunkEnc ++ zl ++ [13, 10, 13, 10]) := by
    rw [show (mem a0).2.toNat = 13 + (RL + (2 + (((V hend.id).toNat - (15 + RL)) +
        ((mem a0).2.toNat - (V hend.id).toNat)))) by omega,
      streamBytes_add, streamBytes_add, streamBytes_add, streamBytes_add, hst, ← hRdef,
      show 0 + 13 = 13 from rfl, hcr, show 13 + RL + 2 = 15 + RL by omega, hb1,
      show 15 + RL + ((V hend.id).toNat - (15 + RL)) = (V hend.id).toNat by omega, hb2, statusBytes_eq]
    simp only [List.append_assoc]
  have hread := readResponse_chunked R hs cs zl te hR hhs hte hch hfcl hcs hz13 hz0
  rw [← hplain, hPB] at hread
  -- the body
  have hb := hbT rfl rfl
  simp only [hbidv, show (28#64 : BitVec 64).toNat = 28 from rfl, contracts, bodyC, List.map_cons,
    List.map_nil, hzv, htb2v, hc21v, h1] at hb
  obtain ⟨xs, hnums, hview, hrevs⟩ := hb htab htab2
  refine ⟨_, xs, hread, rfl, hnums, ?_, by rw [← hr2v] at hrevs ⊢; simpa [hr2v] using hrevs⟩
  show responseView .eventStream (cs.flatMap (·.2)) = some (.arr xs)
  rw [← hbb]
  first
    | exact hview
    | (have hmem : mem (mem (a0 + 2#64)).2 = (V b0.1.id, V b0.2.id) := by rw [hb00v, hb01v]
       rw [hmem] at hview; exact hview)

end Stream

/-- Write `witnessed_call_response_stream.sembook` into `outDir` and print each region's size. -/
def emitResponseStreamBook (outDir : String) : IO Unit := do
  unless checkBookAnchors Stream.book 0 do
    throw (IO.userError "witnessed_call_response_stream: checkBookAnchors fails at resp_check")
  IO.FS.createDirAll outDir
  let bytes := encodeSemBook Stream.book
  IO.FS.writeBinFile s!"{outDir}/witnessed_call_response_stream.sembook" bytes
  IO.println s!"SEMBOOK {outDir}/witnessed_call_response_stream.sembook (name={Stream.book.name}, regions={Stream.book.regions.length}, bytes={bytes.size})"
  for r in Stream.book.regions do
    IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, effects={r.effects.length}"

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.Stream.entry_satisfies
