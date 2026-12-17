import PanZk.WitnessedCall.ResponseHttp

/-! # `PanZk.WitnessedCall.ResponseStream` — the regions of a streamed messages response

The regions that check a streamed messages-API response (`StreamIds.srcs`), at the ids a book
gives them (`StreamIds`): `resp_check` reads the plaintext as one HTTP/1.1 response with status 200,
its chunks into the body, and the body's events with three reveals, `model` (the first event with
`message.model`) and `stop_reason` (the first event with `delta.stop_reason`) shown, the answer (the
`delta.text` of the events, concatenated) committed. The string regions (`str_scan_part`,
`str_scan_full`, `str_table`) and the value commitment (`val_commit`, `val_commit_block`) are the
book's, shared with the request check; the call book (`CallBook.callBook`) places the others from
id 14 (`callStreamIds`). Each event's data value is read as the provider wrote it: `json_lex` and
`json_cp` (`ResponseLex`) rewrite it into the canonical stream the parse trees are checked
against. -/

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

def kMessage : Bytes := ascii "message"
def kModel : Bytes := ascii "model"
def kDelta : Bytes := ascii "delta"
def kStop : Bytes := ascii "stop_reason"
def kText : Bytes := ascii "text"

/-- The paths of the three reveals. -/
def pathModel : List PathSeg := [.key kMessage, .key kModel]
def pathStop : List PathSeg := [.key kDelta, .key kStop]
def pathText : List PathSeg := [.key kDelta, .key kText]

/-- The second automaton's table lies at this cell; the string automaton's at cell `0`. -/
def table2Base : BitVec 64 := 4096#64

/-- `HTTP/1.1 200 `. -/
def statusBytes : List Nat := [72, 84, 84, 80, 47, 49, 46, 49, 32, 50, 48, 48, 32]

theorem statusBytes_eq : ascii "HTTP/1.1 200 " = statusBytes := by decide +kernel

/-- **Where the response regions sit in a book.** The string regions `tx` and the value
commitment at `commit` (`val_commit`) and `commit + 1` (`val_commit_block`) are shared with the
book's other checks; the response's own 29 regions take the ids `base .. base + 28`. -/
structure StreamIds where
  tx : TextIds
  commit : Nat
  base : Nat
  deriving DecidableEq, Repr

namespace StreamIds

variable (s : StreamIds)

/-- `resp_check`, the regions' entry. -/
def entry : Nat := s.base
/-- The second automaton's table region (`ResponseTree.respStep`). -/
def table2 : Nat := s.base + 1
def js : JsonIds := { val := s.base + 2, kind := s.base + 3, tail := s.base + 10, members := s.base + 11 }
def body : BodyIds := { sse := s.base + 12, copy := s.base + 13, commit := s.commit }
def fkModel : List (Nat × Bytes) := [(s.base + 14, kMessage), (s.base + 15, kModel)]
def firstModel : Nat := s.base + 16
def fkStop : List (Nat × Bytes) := [(s.base + 17, kDelta), (s.base + 18, kStop)]
def firstStop : Nat := s.base + 19
def fkText : List (Nat × Bytes) := [(s.base + 20, kDelta), (s.base + 21, kText)]
def textId : Nat := s.base + 22
def bodyId : Nat := s.base + 23
def hexId : Nat := s.base + 24
def hdrId : Nat := s.base + 25
def chunkId : Nat := s.base + 26
/-- `json_lex` and `json_cp`, the event data's lexer. -/
def lexId : Nat := s.base + 27
def cpId : Nat := s.base + 28

/-- `model` and `stop_reason` shown, the answer's text committed. -/
def revs : List Rev := [.first s.firstModel s.fkModel, .first s.firstStop s.fkStop, .text s.textId s.fkText]

/-- The ids fit the words they travel in. -/
def Small : Prop := s.tx.Small ∧ s.commit + 1 < 2 ^ 64 ∧ s.base + 29 < 2 ^ 63

theorem keyPath_model : keyPath s.fkModel = pathModel := rfl
theorem keyPath_stop : keyPath s.fkStop = pathStop := rfl
theorem keyPath_text : keyPath s.fkText = pathText := rfl

end StreamIds

/-- A response check's entry on `(ra, pub)`, calling the body region `bodyId`. The advice `ra`:
`(plaintext cell, plaintext length)`, `(reason length, header list cell)`, `(chunk list cell, body
advice cell)`. With the string automaton's table at cell `0` and the second automaton's at
`table2Base` (anchored by the book's entry: a row-0 call is a region's first activation, so a
region called once per call of a run cannot make it), reads the status line `HTTP/1.1 200 ` with a
printable reason, the header lines (`http_hdr`), the chunks into the body stream the body advice
names, from its offset `0` (`http_chunk`), requires that they end where the plaintext ends, and
checks the body and its reveals in the body region on `(body advice, pub)`: `resp_body` for the
event stream (`resp_check`), `resp_body_json` for one JSON document (`resp_check_json`). -/
def entryProg (s : StreamIds) (bodyId : Nat) : SemM (W .u64) := do
  let ra ← arg0W
  let pub ← arg1W
  let z ← constW 0#64
  let tb2 ← constW table2Base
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
  let okR ← scanOkW s.tx a0.1 z k13 a1.1 14
  requireW okR
  let p1 ← addW k13 a1.1
  let okC ← mW a0.1 p1 [13, 10]
  requireW okC
  let p2 ← addKW p1 2#64
  let hid ← constW (BitVec.ofNat 64 s.hdrId)
  let hend ← callW hid a1.2 p2 [a0.1, z, tb2, z]
  let b0 ← consReadW a2.2.toConsPtr
  let cl1 ← addKW a2.1 1#64
  let cb ← consReadW cl1.toConsPtr
  requireEqW cb.2 z
  let cid ← constW (BitVec.ofNat 64 s.chunkId)
  let cend ← callW cid a2.1 hend [a0.1, b0.1, tb2, b0.2]
  requireEqW cend a0.2
  let bid ← constW (BitVec.ofNat 64 bodyId)
  let _ ← callW bid a2.2 pub [z, tb2]
  pure z

/-- The entry `name` at region `id`, calling the body region `bodyId`. -/
def entrySrcAt (id : Nat) (name : String) (s : StreamIds) (bodyId : Nat) : SemSrc :=
  SemM.region id name 1 (entryProg s bodyId)

def entrySrc (s : StreamIds) : SemSrc := entrySrcAt s.entry "resp_check" s s.bodyId

/-- The response's own regions, in id order from `s.base`. -/
def StreamIds.srcs (s : StreamIds) : List SemSrc :=
  [entrySrc s, tableSrc s.table2 respStep,
    valSrc s.js, nullSrc s.js, trueSrc s.js, falseSrc s.js, numSrc s.tx s.js, strSrc s.tx s.js,
    arrSrc s.js, objSrc s.js, tailSrc s.js, membersSrc s.tx s.js,
    sseSrc s.tx s.js s.lexId s.body.sse, copySrc s.body.copy,
    findSrc (s.base + 14) kMessage, findSrc (s.base + 15) kModel, firstSrc s.firstModel s.body.copy s.fkModel,
    findSrc (s.base + 17) kDelta, findSrc (s.base + 18) kStop, firstSrc s.firstStop s.body.copy s.fkStop,
    findSrc (s.base + 20) kDelta, findSrc (s.base + 21) kText, textSrc s.textId s.body.copy s.fkText,
    bodySrc s.bodyId s.body s.revs, hexSrc s.hexId, hdrSrc s.tx s.hdrId,
    chunkSrc s.tx s.hexId s.body.copy s.chunkId, lexSrc s.cpId s.lexId, cpSrc s.cpId]

/-- What a body region establishes of the body bytes, the body advice cell and the public cell. -/
abbrev BodyProp := Bytes → Heap → BitVec 64 → BitVec 64 → Prop

/-- A body region's contract on `(adv, pub)`, carried `[tb, tb2]`: given the two tables, `P` holds
of the body the advice cell `adv` names (`(stream cell, length)`). -/
def bodyFormC (P : BodyProp) : RegionContract
  | mem, adv, pub, [tb, tb2], _ => TableOk mem tb → TableFor respStep mem tb2 →
      P (streamBytes mem (mem adv).1 0 (mem adv).2.toNat) mem adv pub
  | _, _, _, _, _ => True

/-- What `resp_body` establishes of an event-stream body: its view is an array of values with
RFC 8259 numbers, and every reveal holds of it with the cells at `pub`. -/
def streamP (revs : List Rev) : BodyProp := fun body mem adv pub =>
  ∃ xs : JList, xs.NumsOk ∧ responseView .eventStream body = some (.arr xs) ∧ RevsOk mem xs adv pub 0 revs

theorem bodyC_eq (revs : List Rev) : bodyC revs = bodyFormC (streamP revs) := by
  funext mem adv pub cs ret
  match cs with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: _ :: _ :: _ => rfl

/-- What a response check's entry establishes, given the two tables: the plaintext at the advice is
one whole HTTP/1.1 response with status 200 that `readResponse` reads, and the body region's `P`
holds of its body, the body advice cell and `pub`. -/
def entryFormC (P : BodyProp) : RegionContract
  | mem, ra, pub, [], _ => TableOk mem 0#64 → TableFor respStep mem table2Base → ∃ resp : HttpResponse,
      readResponse (streamBytes mem (mem ra).1 0 (mem ra).2.toNat) = some resp ∧ resp.status = 200 ∧
      P resp.body mem (mem (ra + 2#64)).2 pub
  | _, _, _, _, _ => True

/-- What a run of `resp_check` establishes, given the two tables: the plaintext at the advice is
one whole HTTP/1.1 response with status 200 that `readResponse` reads, its body's view is an array
of values, and every reveal holds of it with the cells at `pub`. -/
def entryC (s : StreamIds) : RegionContract := entryFormC (streamP s.revs)

/-- A book's contract table gives the response regions, the string regions and the value
commitment their contracts at the ids `s` names. -/
structure StreamIds.Agrees (s : StreamIds) (C : Nat → RegionContract) : Prop where
  tx : s.tx.Agrees C
  commit : C s.commit = commitC
  commitBlock : C (s.commit + 1) = commitBlockC
  entry : C s.entry = entryC s
  table2 : C s.table2 = tableC respStep
  js : s.js.Agrees C
  sse : C s.body.sse = sseC
  copy : C s.body.copy = copyC
  fMessage : C (s.base + 14) = findC kMessage
  fModel : C (s.base + 15) = findC kModel
  firstModel : C s.firstModel = firstC (keyPath s.fkModel)
  fDelta1 : C (s.base + 17) = findC kDelta
  fStop : C (s.base + 18) = findC kStop
  firstStop : C s.firstStop = firstC (keyPath s.fkStop)
  fDelta2 : C (s.base + 20) = findC kDelta
  fText : C (s.base + 21) = findC kText
  text : C s.textId = textC (keyPath s.fkText)
  body : C s.bodyId = bodyC s.revs
  hex : C s.hexId = hexC
  hdr : C s.hdrId = hdrC
  chunk : C s.chunkId = chunkC
  lex : C s.lexId = lexC
  cp : C s.cpId = cpC

set_option maxRecDepth 8000 in
/-- **A response check's entry satisfies `entryFormC P`**, at any id `id` of any book whose
contract table gives it that contract, the body region `bodyId` the contract `bodyFormC P`, and
the string, header and chunk regions their contracts at the ids `s` names. -/
theorem entryAt_satisfies (book : SemBook) (s : StreamIds) (hs : s.Small) (C : BookContracts book)
    (htxa : s.tx.Agrees C) (hChdr : C s.hdrId = hdrC) (hCchunk : C s.chunkId = chunkC)
    (id : Nat) (name : String) (bodyId : Nat) (hbid : bodyId < 2 ^ 64) (P : BodyProp)
    (hCe : C id = entryFormC P) (hCb : C bodyId = bodyFormC P) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (entrySrcAt id name s bodyId) := by
  obtain ⟨⟨htxp, _, _⟩, _, hsb⟩ := hs
  have hHd : (BitVec.ofNat 64 s.hdrId).toNat = s.hdrId := toNat_id _ (by unfold StreamIds.hdrId; omega)
  have hCh : (BitVec.ofNat 64 s.chunkId).toNat = s.chunkId := toNat_id _ (by unfold StreamIds.chunkId; omega)
  have hBd : (BitVec.ofNat 64 bodyId).toNat = bodyId := toNat_id _ hbid
  unfold entrySrcAt
  refine regionSatisfiesContract_of_bwp0 book sponge C id name 1 (entryProg s bodyId) ?_
  intro mem a0 a1 V es₁ h0 h1
  rw [hCe]
  by_cases ht : TableOk mem 0#64 ∧ TableFor respStep mem table2Base
  case neg => exact ⟨fun _ _ _ _ _ _ h1' h2' => absurd ⟨h1', h2'⟩ ht⟩
  obtain ⟨htab, htab2⟩ := ht
  simp only [entryProg, arg0W, arg1W]
  rw [sem_pure_bind, sem_pure_bind]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n1 _ _ ⟨hn1, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro tb2 n2 _ _ ⟨hn2, htb2, _, htb2v⟩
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
  refine (bwp_scanOkW s.tx htxp htxa.1 strScanStep strScanStep_lt 14 (by decide) (by omega)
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
  simp only [entryFormC]
  intro _ _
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
  simp only [hhidv, hHd, hChdr, hdrC, List.map_cons, List.map_nil, hc00v, hzv, htb2v, hc11v] at hh
  obtain ⟨hs, hhs, hle1, hlt1, hb1, hfcl, hfte⟩ := hh htab htab2
  obtain ⟨te, hte, hch⟩ := hfte trivial
  rw [hp2N] at hle1
  rw [hp2N, ← hPB] at hb1
  -- the chunks
  have hcb0 : (mem ((mem (a0 + 2#64)).1 + 1#64)).2 = 0#64 := by rw [← hcb1v, hcb0eq rfl, hzv]
  have hc := hcT rfl rfl
  simp only [hcidv, hCh, hCchunk, chunkC, List.map_cons, List.map_nil, hc00v, hb00v, hb01v, htb2v,
    hc20v] at hc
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
  simp only [hbidv, hBd, hCb, bodyFormC, List.map_cons, List.map_nil, hzv, htb2v, hc21v, h1] at hb
  have hP := hb htab htab2
  refine ⟨_, hread, rfl, ?_⟩
  show P (cs.flatMap (·.2)) mem (mem (a0 + 2#64)).2 a1
  rw [← hbb]
  exact hP

/-- **`resp_check` satisfies `entryC`**, in any book whose contract table agrees with the
response regions at the ids `s` names. -/
theorem entry_satisfies (book : SemBook) (s : StreamIds) (hs : s.Small) (C : BookContracts book)
    (hC : s.Agrees C) (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (entrySrc s) :=
  entryAt_satisfies book s hs C hC.tx hC.hdr hC.chunk s.entry "resp_check" s.bodyId
    (by have := hs.2.2; unfold StreamIds.bodyId; omega) (streamP s.revs) hC.entry
    (by rw [hC.body, bodyC_eq]) sponge

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.entry_satisfies PanZk.WitnessedCall.Resp.entryAt_satisfies
