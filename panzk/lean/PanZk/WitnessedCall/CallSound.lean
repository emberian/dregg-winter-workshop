import PanZk.WitnessedCall.CallBook
import PanZk.WitnessedCall.CallBookFacts
import PanZk.WitnessedCall.RecordChunk
import PanZk.WitnessedCall.ResponseStreamSound
import PanZk.Zkvm.SemBookFacts

/-! # `PanZk.WitnessedCall.CallSound` — what a run of the call book establishes

`callBook_sound`: every status-0 run of `call_root` satisfies `callC`: the tables it anchors hold,
and `CallFacts`, what `call_body` establishes given them. Both directions are opened
(`RecordContracts.rootC` of each), the request stream is the one `req_check` checked against the
layout in the arena (`ReqChecked`) over the layout's request length, the response stream is the one
the shape region's check read, and the returned record holds the hash of the two directions'
roots, the layout's digest and the shape's root. The shape is `shape_model` (`ModelFacts`:
`Resp.entryC`, one HTTP/1.1 response with status 200, its event view and the three reveals against
the public cells; the root of the shown values' commitments and the committed text's words) or
`shape_json` or `shape_json_cl` (`JsonFacts`: one HTTP/1.1 response with status 200, framed by
chunks or by `Content-Length`, whose body reads as one JSON document; the root `jsonShapeWords`).

The book's sponge relation is the one `SemVmLinkChecks.trace_sound_real` exports for a
`turboShake12` book (`realSponge`: a one-block `Keccak-p[1600, 12]` sponge instance or a
permutation instance). The record regions are proved over `spongeOf H` and their own book's table
(`RecordContracts.recordContracts`); `rsc_transfer` carries a region theorem to another book, a
smaller sponge relation and a table that agrees with the region's on every id it calls. -/

namespace PanZk.WitnessedCall.Call

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text
open PanZk.WitnessedCall.RecordBook
open PanZk.WitnessedCall.Resp (StreamIds entryC kMessage kModel kDelta kStop kText)
open PanZk.Zkvm.SemVmLinks (SpongeReal PermReal spongeOutOf spongeReal_of_length spongeReal_append)

set_option autoImplicit false

/-! ## 1. The sponge -/

/-- The relation `trace_sound_real` exports for a `turboShake12` book: a one-block sponge
instance (`Keccak-p[1600, 12]`, domain byte `0x1F`) or a permutation instance. -/
def realSponge : SpongeRel := fun io => SpongeReal 12 0x1F io ∨ PermReal 12 io

/-- The book's one-block sponge as a function of eight words. -/
def Hr : Hash8 := spongeOutOf 12 0x1F

theorem real_spongeOf (io : List (BitVec 64)) (h : realSponge io) : spongeOf Hr io := by
  intro hl
  have hs := spongeReal_of_length h (by omega)
  have e : io = io.take 8 ++ io.drop 8 := (List.take_append_drop 8 io).symm
  rw [e] at hs
  exact spongeReal_append (by simp [hl]) hs

/-- A one-block query over the real relation returns `Hr` of its eight words. -/
theorem real_hash (inp out : List (BitVec 64)) (hi : inp.length = 8) (ho : out.length = 4)
    (h : realSponge (inp ++ out)) : out = Hr inp := by
  have := real_spongeOf _ h (by simp [hi, ho])
  rwa [List.drop_left' hi, List.take_left' hi] at this

/-! ## 2. Carrying a region theorem to another book -/

theorem not_ltu (a b : BitVec 64) (h : (~~~ltuMask64 a b).getLsbD 0 = false) : a.toNat < b.toNat := by
  unfold ltuMask64 at h
  cases hd : decide (a.toNat < b.toNat) with
  | true => exact of_decide_eq_true hd
  | false => rw [hd] at h; exact absurd h (by decide)

theorem replyOk_mono {mem : Heap} {sp sp' : SpongeRel} (hsp : ∀ io, sp' io → sp io)
    (qr : Query × Reply) (h : ReplyOk mem sp' qr) : ReplyOk mem sp qr := by
  obtain ⟨q, r⟩ := qr
  cases q with
  | hash ins nout => exact ⟨h.1, hsp _ h.2⟩
  | _ => exact h

/-- **A region theorem in another book.** A region satisfies, in any book, under a smaller sponge
relation, a contract table `C'` that asks no more of the region's callees than `C` does and gives
the region a contract its own establishes. (A contract table names its book only in its type.) -/
theorem rsc_transfer (book book' : SemBook) (sp sp' : SpongeRel) (C : BookContracts book)
    (C' : BookContracts book') (src : SemSrc) (hsp : ∀ io, sp' io → sp io)
    (hC : ∀ r mem a0 a1 cs ret, C' r mem a0 a1 cs ret → C r mem a0 a1 cs ret)
    (hR : ∀ mem a0 a1 cs ret, C src.regionId mem a0 a1 cs ret → C' src.regionId mem a0 a1 cs ret)
    (h : RegionSatisfiesContract book sp C src) : RegionSatisfiesContract book' sp' C' src := by
  intro mem a0 a1 fuelIn cs rs hcs hok hlog
  apply hR
  apply h mem a0 a1 fuelIn cs rs hcs hok
  intro qr hqr
  obtain ⟨hr, hc⟩ := hlog qr hqr
  exact ⟨replyOk_mono hsp qr hr, fun c hcr hst => hC _ _ _ _ _ _ (hc c hcr hst)⟩

/-! ## 3. The call contract -/

/-- The four words of the commitment of the shown value the public cell `cell` names (its stream
cell and length), under the 32 salt bytes at cell `zs`. -/
def shownWords (mem : Heap) (zs : BitVec 64) (cell : BitVec 64 × BitVec 64) : List (BitVec 64) :=
  leWords4 (valueCommitBytes (streamBytes mem zs 0 32) (streamBytes mem cell.1 0 cell.2.toNat))

/-- The four words of the committed text's commitment: the cell `pub + 2` points to them. -/
def textWords (mem : Heap) (pub : BitVec 64) : List (BitVec 64) :=
  [(mem (mem (pub + 2#64)).1).1, (mem (mem (pub + 2#64)).1).2,
    (mem ((mem (pub + 2#64)).1 + 1#64)).1, (mem ((mem (pub + 2#64)).1 + 1#64)).2]

/-- The words the shown values and the committed text add to the root. -/
def revealWords (mem : Heap) (pub zs : BitVec 64) : List (BitVec 64) :=
  Hr (Hr (shownWords mem zs (mem pub) ++ shownWords mem zs (mem (pub + 1#64))) ++ textWords mem pub)

/-- The four zero words a shape root starts from when it is not a model API's. -/
def zeroW4 : List (BitVec 64) := List.replicate 4 0#64

/-- The root of a response whose body is one JSON document, from the record `R` of its reveals:
`H(0⁴ ‖ H([1, 0, 0, 0] ‖ R))`. -/
def jsonRootOf (R : List (BitVec 64)) : List (BitVec 64) := Hr (zeroW4 ++ Hr ([1#64, 0#64, 0#64, 0#64] ++ R))

/-- The root of a response whose body is one JSON document and nothing revealed:
`H(0⁴ ‖ H([1, 0, 0, 0] ‖ 0⁴))`. -/
def jsonShapeWords : List (BitVec 64) := jsonRootOf zeroW4

/-- The body advice of the response check at the call advice `a`, and the document's node and
canonical stream it names (`ResponseJsonBody`). -/
def bodyAdv (mem : Heap) (a : BitVec 64) : BitVec 64 := (mem ((mem (a + 1#64)).2 + 2#64)).2
def docNode (mem : Heap) (a : BitVec 64) : BitVec 64 := (mem (bodyAdv mem a + 1#64)).1
def docStream (mem : Heap) (a : BitVec 64) : BitVec 64 := (mem (bodyAdv mem a + 1#64)).2

/-- **What `shape_model` establishes** on the call advice `a` (cells `(lay, ra)` at `a + 1`,
`(pub, zs)` at `a + 2`) and its returned record `ret`: `resp_check`'s contract on `(ra, pub)`, the
shown values' runs shorter than `2^40` bytes, and the record holds `revealWords`. -/
def ModelFacts (mem : Heap) (a ret : BitVec 64) : Prop :=
  entryC callStreamIds mem (mem (a + 1#64)).2 (mem (a + 2#64)).1 [] 0#64 ∧
    (mem (mem (a + 2#64)).1).2.toNat < 2 ^ 40 ∧ (mem ((mem (a + 2#64)).1 + 1#64)).2.toNat < 2 ^ 40 ∧
    digestAt mem ret = revealWords mem (mem (a + 2#64)).1 (mem (a + 2#64)).2

/-- **What `shape_json` or `shape_json_cl` establishes** on the call advice `a` and its returned
record `ret`: the response check's contract on `(ra, pub)` (one HTTP/1.1 response with status 200
whose body reads as one JSON document, the value the tree at `docNode` holds), and for that value
a list of reveals, each a path, the value at it and a 32-byte salt, whose chain under the 32 bytes
at `zs` the record's root `jsonRootOf` holds. -/
def JsonFacts (mem : Heap) (a ret : BitVec 64) : Prop :=
  Resp.entryFormC Resp.jsonP mem (mem (a + 1#64)).2 (mem (a + 2#64)).1 [] 0#64 ∧
    ∀ v, Resp.Tree mem (docStream mem a) v (docNode mem a) →
      ∃ items : List (List PathSeg × JVal × Bytes), (∀ it ∈ items, Resp.ItemOk v it) ∧
        digestAt mem ret = jsonRootOf (Resp.revChain Hr (streamBytes mem (mem (a + 2#64)).2 0 32) items)

def modelC : RegionContract
  | mem, a, _, [], ret => ModelFacts mem a ret
  | _, _, _, _, _ => True

def jsonShapeC : RegionContract
  | mem, a, _, [], ret => JsonFacts mem a ret
  | _, _, _, _, _ => True

/-- **What a run of `call_body` establishes** on the call advice `a` (cells `(respAdv, reqAdv)`,
`(lay, ra)`, `(pub, zs)`, `(form, 0)`) and its returned record `ret`: both directions' `dir_root`
contracts with their returned records `rr`, `rq`; the request stream at the request direction's
base is checked against the layout at `lay` (`ReqChecked`), its length the layout's request
length; the response check's plaintext is the response direction's stream; a shape region's facts
hold with its returned record `sp` (`ModelFacts` or `JsonFacts`); and the returned record holds
`Hr (Hr (Hr (rr ‖ rq) ‖ D) ‖ sp)`, `D` the layout's digest record at `lay + 4`. -/
def CallFacts (mem : Heap) (a ret : BitVec 64) : Prop :=
  ∃ rr rq sp : BitVec 64,
    rootC Hr mem (mem a).1 0#64 [] rr ∧ rootC Hr mem (mem a).2 1#64 [] rq ∧
    ReqChecked realSponge mem (adviceWord mem (mem a).2 15) (mem (a + 1#64)).1 ∧
    adviceWord mem (mem a).2 16 = (mem (mem (a + 1#64)).1).2 ∧
    mem (mem (a + 1#64)).2 = (adviceWord mem (mem a).1 15, adviceWord mem (mem a).1 16) ∧
    (ModelFacts mem a sp ∨ JsonFacts mem a sp) ∧
    digestAt mem ret = Hr (Hr (Hr (digestAt mem rr ++ digestAt mem rq) ++ digestAt mem ((mem (a + 1#64)).1 + 4#64)) ++
      digestAt mem sp)

/-- The two automata's tables: the string automaton's at cell `0`, the response automaton's at
`Resp.table2Base`. -/
def Tables (mem : Heap) : Prop := TableOk mem 0#64 ∧ TableFor Resp.respStep mem Resp.table2Base

/-- `call_body`'s contract: given the tables, `CallFacts`. -/
def bodyC : RegionContract
  | mem, a, _, [], ret => Tables mem → CallFacts mem a ret
  | _, _, _, _, _ => True

/-- **`call_root`'s contract**: the tables hold and `CallFacts` of the advice and the returned
record. -/
def callC : RegionContract
  | mem, a, _, [], ret => Tables mem ∧ CallFacts mem a ret
  | _, _, _, _, _ => True

/-- The contract table of the call book. -/
def callContracts : BookContracts callBook
  | 0 => rootC Hr | 1 => kdfC | 2 => startC Hr | 3 => RecordBook.chunkC Hr | 4 => endC Hr
  | 5 => callC | 6 => partC | 7 => fullC | 8 => tableC strScanStep
  | 9 => checkC realSponge | 10 => litsC realSponge | 11 => runsC realSponge
  | 12 => commitC | 13 => commitBlockC
  | 14 => entryC callStreamIds | 15 => tableC Resp.respStep
  | 16 => Resp.valC | 17 => Resp.valC | 18 => Resp.valC | 19 => Resp.valC | 20 => Resp.valC
  | 21 => Resp.valC | 22 => Resp.valC | 23 => Resp.valC
  | 24 => Resp.tailC | 25 => Resp.membersC | 26 => Resp.sseC | 27 => Resp.copyC
  | 28 => Resp.findC kMessage | 29 => Resp.findC kModel | 30 => Resp.firstC (Resp.keyPath callStreamIds.fkModel)
  | 31 => Resp.findC kDelta | 32 => Resp.findC kStop | 33 => Resp.firstC (Resp.keyPath callStreamIds.fkStop)
  | 34 => Resp.findC kDelta | 35 => Resp.findC kText | 36 => Resp.textC (Resp.keyPath callStreamIds.fkText)
  | 37 => Resp.bodyC callStreamIds.revs | 38 => Resp.hexC | 39 => Resp.hdrC | 40 => Resp.chunkC
  | 41 => Resp.lexC | 42 => Resp.cpC
  | 43 => bodyC
  | 44 => modelC | 45 => jsonShapeC | 46 => jsonShapeC
  | 47 => Resp.entryFormC Resp.jsonP | 48 => Resp.bodyFormC Resp.jsonP | 49 => Resp.entryFormC Resp.jsonP
  | 50 => Resp.hdrClC | 51 => Resp.decC
  | 52 => Resp.nthC | 53 => Resp.keyDynC | 54 => Resp.pathC | 55 => Resp.digestC Hr
  | 56 => Resp.revealsC Hr
  | _ => fun _ _ _ _ _ => True

theorem callStreamIds_small : callStreamIds.Small := ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩

theorem callStreamIds_agrees : callStreamIds.Agrees callContracts where
  tx := ⟨rfl, rfl, rfl⟩
  commit := rfl
  commitBlock := rfl
  entry := rfl
  table2 := rfl
  js := ⟨rfl, fun i hi => by
    match i, hi with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl,
    rfl, rfl⟩
  sse := rfl
  copy := rfl
  fMessage := rfl
  fModel := rfl
  firstModel := rfl
  fDelta1 := rfl
  fStop := rfl
  firstStop := rfl
  fDelta2 := rfl
  fText := rfl
  text := rfl
  body := rfl
  hex := rfl
  hdr := rfl
  chunk := rfl
  lex := rfl
  cp := rfl

theorem callReqIds_small : callReqIds.Small :=
  ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩

theorem callReqIds_agrees : callReqIds.Agrees realSponge callContracts :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. The record regions in the call book -/

theorem callContracts_record : ∀ (r : Nat) (mem : Heap) (a0 a1 : BitVec 64) (cs : List (BitVec 64))
    (ret : BitVec 64), callContracts r mem a0 a1 cs ret → recordContracts Hr r mem a0 a1 cs ret
  | 0, _, _, _, _, _, h => h
  | 1, _, _, _, _, _, h => h
  | 2, _, _, _, _, _, h => h
  | 3, _, _, _, _, _, h => h
  | 4, _, _, _, _, _, h => h
  | r + 5, _, _, _, _, _, _ => by
    simp [recordContracts, ridRoot, ridKdf, ridStart, ridChunk, ridEnd]

theorem record_call (r : Nat) (hr : r < 5) (mem : Heap) (a0 a1 : BitVec 64) (cs : List (BitVec 64))
    (ret : BitVec 64) (h : recordContracts Hr r mem a0 a1 cs ret) : callContracts r mem a0 a1 cs ret := by
  match r, hr with
  | 0, _ => exact h
  | 1, _ => exact h
  | 2, _ => exact h
  | 3, _ => exact h
  | 4, _ => exact h

/-- A region's id is the one it was built with (whatever its slot base). -/
theorem regionC_id (regionId : Nat) (name : String) (cost ncarry : Nat) (prog : SP Nat) :
    (SP.regionC regionId name cost ncarry prog).regionId = regionId := by
  unfold SP.regionC
  dsimp only
  split <;> rfl

theorem record_in_call (src : SemSrc) (hid : src.regionId < 5)
    (h : RegionSatisfiesContract recordBook (spongeOf Hr) (recordContracts Hr) src) :
    RegionSatisfiesContract callBook realSponge callContracts src :=
  rsc_transfer recordBook callBook _ _ _ _ src real_spongeOf callContracts_record
    (fun mem a0 a1 cs ret => record_call _ hid mem a0 a1 cs ret) h

/-! ## 5. `call_body` and `call_root` -/

theorem and_ones_bit (x : BitVec 64) : (BitVec.allOnes 64 &&& x).getLsbD 0 = x.getLsbD 0 := by
  simp

theorem shape_model_satisfies : RegionSatisfiesContract callBook realSponge callContracts shapeModelSrc := by
  apply regionSatisfiesContract_of_opsBWP0 callBook realSponge callContracts _ (by decide +kernel)
    (by decide +kernel)
  intro mem a0 a1 fuelIn
  sop_bvcgen (kernel)
  rw [show shapeModelSrc.regionId = 44 by decide +kernel]
  show ModelFacts mem a0 _
  have hent : entryC callStreamIds mem v7 v10 [] v13 := hcall9 rfl
  have hl0 : v15.toNat < 2 ^ 40 := not_ltu _ _ htrap20
  have hl1 : v19.toNat < 2 ^ 40 := not_ltu _ _ htrap23
  have hm0 : digestAt mem v30 = shownWords mem v11 (mem v10) := (hcall25 rfl) (by decide) hl0
  have hm1 : digestAt mem v31 = shownWords mem v11 (mem v17) := (hcall26 rfl) (by decide) hl1
  have e1 := real_hash _ _ rfl rfl hhash41
  have e2 := real_hash _ _ rfl rfl hhash42
  refine ⟨hent, hl0, hl1, ?_⟩
  show [(mem v60).1, (mem v60).2, (mem (v60 ^^^ 1#64)).1, (mem (v60 ^^^ 1#64)).2] =
    Hr (Hr (shownWords mem v11 (mem v10) ++ shownWords mem v11 (mem v17)) ++ textWords mem v10)
  rw [halloc43.1, halloc43.2, ← hm0, ← hm1]
  show [v56, v57, v58, v59] = _
  have k1 : Hr (digestAt mem v30 ++ digestAt mem v31) = [v52, v53, v54, v55] := e1.symm
  have k2 : Hr ([v52, v53, v54, v55] ++ textWords mem v10) = [v56, v57, v58, v59] := e2.symm
  rw [k1, k2]

theorem shape_json_satisfies : RegionSatisfiesContract callBook realSponge callContracts shapeJsonSrc := by
  apply regionSatisfiesContract_of_opsBWP0 callBook realSponge callContracts _ (by decide +kernel)
    (by decide +kernel)
  intro mem a0 a1 fuelIn
  sop_bvcgen (kernel)
  rw [show shapeJsonSrc.regionId = 45 by decide +kernel]
  show JsonFacts mem a0 _
  have hent : Resp.entryFormC Resp.jsonP mem v7 v10 [] v13 := hcall9 rfl
  have hrev : Resp.revealsC Hr mem v10 v20 [v21, v11] v23 := hcall17 rfl
  have e1 := real_hash _ _ rfl rfl hhash24
  have e2 := real_hash _ _ rfl rfl hhash25
  refine ⟨hent, fun v hv => ?_⟩
  obtain ⟨items, hitems, hR⟩ := hrev v hv
  refine ⟨items, hitems, ?_⟩
  show [(mem v40).1, (mem v40).2, (mem (v40 ^^^ 1#64)).1, (mem (v40 ^^^ 1#64)).2] = _
  rw [halloc26.1, halloc26.2]
  show [v36, v37, v38, v39] = Hr (zeroW4 ++ Hr ([1#64, 0#64, 0#64, 0#64] ++ _))
  rw [e2, ← hR]
  have k : [v32, v33, v34, v35] = Hr ([1#64, 0#64, 0#64, 0#64] ++ digestAt mem v23) := e1
  show Hr (zeroW4 ++ [v32, v33, v34, v35]) = _
  rw [k]

theorem shape_json_cl_satisfies : RegionSatisfiesContract callBook realSponge callContracts shapeJsonClSrc := by
  apply regionSatisfiesContract_of_opsBWP0 callBook realSponge callContracts _ (by decide +kernel)
    (by decide +kernel)
  intro mem a0 a1 fuelIn
  sop_bvcgen (kernel)
  rw [show shapeJsonClSrc.regionId = 46 by decide +kernel]
  show JsonFacts mem a0 _
  have hent : Resp.entryFormC Resp.jsonP mem v7 v10 [] v13 := hcall9 rfl
  have hrev : Resp.revealsC Hr mem v10 v20 [v21, v11] v23 := hcall17 rfl
  have e1 := real_hash _ _ rfl rfl hhash24
  have e2 := real_hash _ _ rfl rfl hhash25
  refine ⟨hent, fun v hv => ?_⟩
  obtain ⟨items, hitems, hR⟩ := hrev v hv
  refine ⟨items, hitems, ?_⟩
  show [(mem v40).1, (mem v40).2, (mem (v40 ^^^ 1#64)).1, (mem (v40 ^^^ 1#64)).2] = _
  rw [halloc26.1, halloc26.2]
  show [v36, v37, v38, v39] = Hr (zeroW4 ++ Hr ([1#64, 0#64, 0#64, 0#64] ++ _))
  rw [e2, ← hR]
  have k : [v32, v33, v34, v35] = Hr ([1#64, 0#64, 0#64, 0#64] ++ digestAt mem v23) := e1
  show Hr (zeroW4 ++ [v32, v33, v34, v35]) = _
  rw [k]

theorem call_body_satisfies : RegionSatisfiesContract callBook realSponge callContracts callBodySrc := by
  apply regionSatisfiesContract_of_opsBWP0 callBook realSponge callContracts _ (by decide +kernel)
    (by decide +kernel)
  intro mem a0 a1 fuelIn
  sop_bvcgen (kernel)
  rw [show callBodySrc.regionId = 43 by decide +kernel]
  show bodyC mem a0 a1 [] _
  intro htabs
  -- the two directions and the request check
  have htab : TableOk mem 0#64 := htabs.1
  have hr : rootC Hr mem v4 0#64 [] v12 := hcall8 rfl
  have hq : rootC Hr mem v5 1#64 [] v13 := hcall9 rfl
  have hchk : v27 = v8 + 4#64 ∧ ReqChecked realSponge mem v17 v8 := (hcall21 rfl) htab
  have hlen : v20 = v23 := neZero_false _ _ htrap19
  have hpt : v36 = v31 := neZero_false _ _ htrap31
  have hpl : v37 = v34 := neZero_false _ _ htrap34
  -- the shape
  have hf : v44.toNat < 3 := by
    have h := htrap42
    change (BitVec.allOnes 64 &&& ~~~ltuMask64 v44 v46).getLsbD 0 = false at h
    rw [and_ones_bit] at h
    exact not_ltu _ _ h
  have hsh : ModelFacts mem a0 v52 ∨ JsonFacts mem a0 v52 := by
    have hc := hcall45 rfl
    have hid : (44#64 + v44).toNat = 44 + v44.toNat := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rcases (by omega : v44.toNat = 0 ∨ v44.toNat = 1 ∨ v44.toNat = 2) with h | h | h
    · exact Or.inl (by
        have hc' : callContracts 44 mem a0 0#64 [] v52 := by
          rw [show (44 : Nat) = 44 + v44.toNat by omega, ← hid]; exact hc
        exact hc')
    · exact Or.inr (by
        have hc' : callContracts 45 mem a0 0#64 [] v52 := by
          rw [show (45 : Nat) = 44 + v44.toNat by omega, ← hid]; exact hc
        exact hc')
    · exact Or.inr (by
        have hc' : callContracts 46 mem a0 0#64 [] v52 := by
          rw [show (46 : Nat) = 44 + v44.toNat by omega, ← hid]; exact hc
        exact hc')
  -- the sponge steps
  have e66 := real_hash _ _ rfl rfl hhash66
  have e67 := real_hash _ _ rfl rfl hhash67
  have e68 := real_hash _ _ rfl rfl hhash68
  refine ⟨v12, v13, v52, hr, hq, hchk.2, hlen, Prod.ext hpt hpl, hsh, ?_⟩
  show [(mem v93).1, (mem v93).2, (mem (v93 ^^^ 1#64)).1, (mem (v93 ^^^ 1#64)).2] =
    Hr (Hr (Hr (digestAt mem v12 ++ digestAt mem v13) ++ digestAt mem (v8 + 4#64)) ++ digestAt mem v52)
  rw [halloc69.1, halloc69.2, ← hchk.1]
  show [v89, v90, v91, v92] = _
  have k1 : Hr (digestAt mem v12 ++ digestAt mem v13) = [v81, v82, v83, v84] := e66.symm
  have k2 : Hr ([v81, v82, v83, v84] ++ digestAt mem v27) = [v85, v86, v87, v88] := e67.symm
  have k3 : Hr ([v85, v86, v87, v88] ++ digestAt mem v52) = [v89, v90, v91, v92] := e68.symm
  rw [k1, k2, k3]

theorem call_root_satisfies : RegionSatisfiesContract callBook realSponge callContracts callRootSrc := by
  apply regionSatisfiesContract_of_opsBWP0 callBook realSponge callContracts _ (by decide +kernel)
    (by decide +kernel)
  intro mem a0 a1 fuelIn
  sop_bvcgen (kernel)
  rw [show callRootSrc.regionId = 5 by decide +kernel]
  show callC mem a0 a1 [] v8
  have h3 : tableC strScanStep mem 0#64 0#64 [0#64] v5 := hcall3 rfl
  have h4 : tableC Resp.respStep mem 0#64 0#64 [Resp.table2Base] v6 := hcall4 rfl
  have ht : Tables mem := ⟨table_of_row0 mem _ _ _ _ h3, table_of_row0 mem _ _ _ _ h4⟩
  have hb : bodyC mem a0 0#64 [] v8 := hcall6 rfl
  exact ⟨ht, hb ht⟩

theorem rootSrc_id : rootSrc.regionId = ridRoot := regionC_id _ _ _ _ _
theorem recStartSrc_id : recStartSrc.regionId = ridStart := regionC_id _ _ _ _ _
theorem chunkSrc_id : chunkSrc.regionId = ridChunk := regionC_id _ _ _ _ _
theorem recEndSrc_id : recEndSrc.regionId = ridEnd := regionC_id _ _ _ _ _

/-! ## 6. The book -/

theorem callBook_srcs : callBook.srcs = callBookHead ++ callStreamIds.srcs ++ [callBodySrc] ++ callBookTail := rfl

attribute [local irreducible] RegionSatisfiesContract in
/-- **Every region of the call book satisfies its contract** in `callContracts`, under the
relation `trace_sound_real` exports: the record regions by their own theorems carried over
(`record_in_call`), `call_root` by `call_root_satisfies`, the text, request and value-commitment
regions by theirs at the call book's ids, the response regions by `Resp.srcs_satisfy`.
(`RegionSatisfiesContract` is irreducible here: elaborating `kdf_satisfies` applied otherwise
reduces its conclusion, and with it the `kdf` region's program.) -/
theorem callBook_regions : ∀ src ∈ callBook.srcs, RegionSatisfiesContract callBook realSponge callContracts src := by
  intro src hsrc
  rw [callBook_srcs] at hsrc
  rcases List.mem_append.mp hsrc with h | h
  case inr =>
    clear hsrc
    simp only [callBookTail, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact shape_model_satisfies
    · exact shape_json_satisfies
    · exact shape_json_cl_satisfies
    · exact Resp.jsonEntry_satisfies callBook callStreamIds callStreamIds_small callContracts callStreamIds_agrees
        ridJsonEntry ridJsonBody (by decide) rfl rfl realSponge
    · exact Resp.jsonBody_satisfies callBook ridJsonBody _ _ (by decide) (by decide) callContracts rfl rfl rfl
        realSponge
    · exact Resp.jsonEntryCl_satisfies callBook callStreamIds callStreamIds_small callContracts
        callStreamIds_agrees ridHdrCl (by decide) rfl ridJsonClEntry ridJsonBody (by decide) rfl rfl realSponge
    · exact Resp.hdrCl_satisfies callBook callTextIds (by decide) ridDec ridHdrCl (by decide) (by decide)
        callContracts rfl rfl rfl realSponge
    · exact Resp.dec_satisfies callBook ridDec (by decide) callContracts rfl realSponge
    · exact Resp.nth_satisfies callBook ridNth (by decide) callContracts rfl realSponge
    · exact Resp.keyDyn_satisfies callBook callStreamIds.body.copy ridKey (by decide) (by decide) callContracts
        rfl rfl realSponge
    · exact Resp.path_satisfies callBook ridKey ridNth ridPath (by decide) (by decide) (by decide) callContracts
        rfl rfl rfl realSponge
    · exact rsc_transfer callBook callBook _ _ callContracts callContracts _ real_spongeOf (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ h => h)
        (Resp.digest_satisfies callBook Hr callStreamIds.commit ridDigest (by decide) (by decide) callContracts
          rfl rfl)
    · exact rsc_transfer callBook callBook _ _ callContracts callContracts _ real_spongeOf (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ h => h)
        (Resp.reveals_satisfies callBook Hr ridPath ridDigest callStreamIds.commit ridReveals (by decide) (by decide)
          (by decide) (by decide) callContracts rfl rfl rfl rfl)
  rcases List.mem_append.mp h with h | h
  case inr =>
    clear hsrc
    rw [List.mem_singleton.mp h]
    exact call_body_satisfies
  rcases List.mem_append.mp h with h | h
  · clear hsrc
    simp only [callBookHead, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact record_in_call _ (by rw [rootSrc_id]; decide) (root_satisfies Hr)
    · exact record_in_call _ (by rw [RecordKdf.kdf_regionId]; decide) (RecordKdf.kdf_satisfies Hr)
    · exact record_in_call _ (by rw [recStartSrc_id]; decide) (start_satisfies Hr)
    · exact record_in_call _ (by rw [chunkSrc_id]; decide) (chunk_satisfies Hr)
    · exact record_in_call _ (by rw [recEndSrc_id]; decide) (end_satisfies Hr)
    · exact call_root_satisfies
    · exact part_satisfies callBook callTextIds callReqIds_small.1 callContracts callReqIds_agrees.1 realSponge
    · exact full_satisfies callBook callTextIds callReqIds_small.1 callContracts callReqIds_agrees.1 realSponge
    · exact table_satisfies callBook 8 (by decide) strScanStep callContracts rfl realSponge
    · exact check_satisfiesR callBook callReqIds callReqIds_small realSponge callContracts callReqIds_agrees
    · exact lits_satisfies callBook callReqIds callReqIds_small realSponge callContracts callReqIds_agrees
    · exact runs_satisfies callBook callReqIds callReqIds_small realSponge callContracts callReqIds_agrees
    · exact commit_satisfies callBook 12 (by decide) callContracts rfl rfl realSponge
    · exact commitBlock_satisfies callBook 13 (by decide) callContracts rfl realSponge (fun _ h => h)
  · clear hsrc
    exact Resp.srcs_satisfy callBook callStreamIds callStreamIds_small callContracts callStreamIds_agrees
      realSponge src h


/-- **Soundness of the call book.** On any heap, every run of the entry `call_root` with nothing
carried that ends with status `0`, over the relation `trace_sound_real` exports, satisfies `callC`:
the two automata's tables are in the arena (`Tables`) and `CallFacts` holds of the call advice and
the returned record: both directions' records open under secrets whose commitments enter their
roots (`rootC`), the request stream is checked against the layout in the arena and has its length,
the response stream is the one the shape region checked (`ModelFacts`: an event stream with the
three reveals; `JsonFacts`: one JSON document), and the returned record holds the hash of the
roots, the layout's digest and the shape's root.

Who discharges the hypotheses: `hsem` (with `realSponge`) is what `SemVmLinkChecks.trace_sound_real`
gives an accepted trace of `callBook` (`prove_sembook_sound`'s premise); `hentry`, `hcarry` are the
statement's entry region and the root call's empty carry, read off the public statement. The anchor
gate is the theorem `callBook_anchors` (`CallBookFacts`). -/
theorem callBook_sound (mem : Heap) (rec : SRec)
    (hsem : BookSem callBook mem realSponge rec) (hentry : rec.region = BitVec.ofNat 64 ridCall)
    (hcarry : rec.carry = []) (hok : rec.status = 0#64) :
    callC mem rec.arg0 rec.arg1 [] rec.ret := by
  have h := prove_sembook_sound callBook ridCall callBook_anchors realSponge callContracts callBook_regions
    mem rec hsem hentry hok
  rw [hcarry] at h
  exact h


end PanZk.WitnessedCall.Call


#assert_std_axioms PanZk.WitnessedCall.Call.call_root_satisfies PanZk.WitnessedCall.Call.callBook_regions
  PanZk.WitnessedCall.Call.shape_model_satisfies PanZk.WitnessedCall.Call.shape_json_satisfies
  PanZk.WitnessedCall.Call.shape_json_cl_satisfies
  PanZk.WitnessedCall.Call.callBook_sound PanZk.WitnessedCall.Call.rsc_transfer
