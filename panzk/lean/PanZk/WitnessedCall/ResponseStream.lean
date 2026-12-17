import PanZk.WitnessedCall.ResponseBody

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

/-- `resp_stream_check` (0, the entry) on `(adv, pub)`: certifies both tables and runs `resp_body`. -/
def entryProg : SemM (W .u64) := do
  let adv ← arg0W
  let pub ← arg1W
  let z ← constW 0#64
  let tb2 ← constW table2Base
  let _ ← callRow0W 3 z z [z]
  let _ ← callRow0W 4 z z [tb2]
  let bid ← constW 28#64
  let _ ← callW bid adv pub [z, tb2]
  pure z

def entrySrc : SemSrc := SemM.region 0 "resp_stream_check" 1 entryProg

def book : SemBook :=
  { name := "witnessed_call_response_stream", hashKind := .turboShake12, rootMode := .retWord,
    srcs := [entrySrc, scanPartSrc tx, scanFullSrc tx, tableSrc 3 strScanStep, tableSrc 4 respStep,
      valSrc js, nullSrc js, trueSrc js, falseSrc js, numSrc tx js, strSrc tx js, arrSrc js, objSrc js,
      tailSrc js, membersSrc tx js, sseSrc tx js 15, copySrc 16, commitSrc 17, commitBlockSrc 18,
      findSrc 19 kMessage, findSrc 20 kModel, firstSrc 21 16 fkModel,
      findSrc 22 kDelta, findSrc 23 kStop, firstSrc 24 16 fkStop,
      findSrc 25 kDelta, findSrc 26 kText, textSrc 27 16 fkText, bodySrc 28 ids revs] }

/-- The entry's contract: `resp_body`'s, with the tables certified. -/
def entryC : RegionContract
  | mem, adv, pub, [], _ => ∃ xs : JList, xs.NumsOk ∧
      responseView .eventStream (streamBytes mem (mem adv).1 0 (mem adv).2.toNat) = some (.arr xs) ∧
      RevsOk mem xs adv pub 0 revs
  | _, _, _, _, _ => True

def contracts : BookContracts book
  | 0 => entryC | 1 => partC | 2 => fullC | 3 => tableC strScanStep | 4 => tableC respStep
  | 5 => valC | 6 => valC | 7 => valC | 8 => valC | 9 => valC | 10 => valC | 11 => valC | 12 => valC
  | 13 => tailC | 14 => membersC | 15 => sseC | 16 => copyC | 17 => commitC | 18 => commitBlockC
  | 19 => findC kMessage | 20 => findC kModel | 21 => firstC (keyPath fkModel)
  | 22 => findC kDelta | 23 => findC kStop | 24 => firstC (keyPath fkStop)
  | 25 => findC kDelta | 26 => findC kText | 27 => textC (keyPath fkText)
  | 28 => bodyC revs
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

theorem entry_satisfies (sponge : SpongeRel) : RegionSatisfiesContract book sponge contracts entrySrc := by
  unfold entrySrc
  refine regionSatisfiesContract_of_bwp0 book sponge contracts 0 "resp_stream_check" 1 entryProg ?_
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
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro bid n5 _ _ ⟨hn5, hbid, _, hbidv⟩
  refine (bwp_callW (by omega) (by dsimp only; omega) (by dsimp only; omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega)).step ?_
  intro _ n6 _ _ ⟨hn6, _, hbT, _⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  have h3 := htT rfl rfl
  simp only [show (BitVec.ofNat 64 3).toNat = 3 from rfl, contracts, List.map_cons, List.map_nil, hzv] at h3
  have h4 := htT2 rfl rfl
  simp only [show (BitVec.ofNat 64 4).toNat = 4 from rfl, contracts, List.map_cons, List.map_nil, hzv,
    htb2v] at h4
  have hb := hbT rfl rfl
  simp only [hbidv, show (28#64 : BitVec 64).toNat = 28 from rfl, contracts, bodyC, List.map_cons,
    List.map_nil, hzv, htb2v] at hb
  have hb' := hb (table_of_row0 mem strScanStep _ _ _ h3) (table_of_row0 mem respStep _ _ _ h4)
  simp only [h0, h1] at hb'
  exact hb'

set_option maxRecDepth 100000 in
theorem book_anchors : checkBookAnchors book 0 = true := by decide +kernel

set_option maxRecDepth 8000 in
/-- **Soundness of the streamed-response body check.** On any heap, with a sponge that is the
book's permutation, every run of `resp_stream_check` on `(adv, pub)` that ends with status `0` has:
the `blen` bytes of the stream the advice cell `adv` names read, as an event stream
(`responseView .eventStream`), as an array `xs` of values with RFC 8259 numbers; the first event
with `message.model` has there the value whose serialization is the run the cell `pub` names, the
first event with `delta.stop_reason` likewise for the cell `pub + 1`, and the concatenated
`delta.text` of the events is UTF-8 and its commitment `valueCommitBytes salt (esc text)` is the
four words at the cell `pub + 2` points to (`RevsOk`). -/
theorem book_sound (mem : Heap) (sponge : SpongeRel)
    (hsp : ∀ io, sponge io → PanZk.Zkvm.SemVmLinks.SpongeReal 12 0x1F io ∨ PanZk.Zkvm.SemVmLinks.PermReal 12 io)
    (rec : SRec) (hsem : BookSem book mem sponge rec) (hentry : rec.region = 0#64)
    (hcarry : rec.carry = []) (hok : rec.status = 0#64) :
    ∃ xs : JList, xs.NumsOk ∧
      responseView .eventStream
        (streamBytes mem (mem rec.arg0).1 0 (mem rec.arg0).2.toNat) = some (.arr xs) ∧
      RevsOk mem xs rec.arg0 rec.arg1 0 revs := by
  have hk := keys_ok
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
  obtain ⟨hk1, hk2, hk3, hk4, hk5⟩ := hk
  have hfk : ∀ fk ∈ [fkModel, fkStop, fkText], ∀ p ∈ fk, p.1 < 2 ^ 64 ∧ contracts p.1 = findC p.2 := by
    intro fk hfk p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfk
    rcases hfk with rfl | rfl | rfl <;>
      (simp only [fkModel, fkStop, fkText, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with rfl | rfl <;> exact ⟨by decide, rfl⟩)
  have hag : ∀ r ∈ revs, RevAgrees contracts r := by
    intro r hr
    simp only [revs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
  have h := prove_sembook_sound book 0 book_anchors sponge contracts (by
    intro src hsrc
    simp only [book, List.mem_cons, List.not_mem_nil, or_false] at hsrc
    rcases hsrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact entry_satisfies sponge
    · exact part_satisfies book tx tx_small contracts tx_agrees sponge
    · exact full_satisfies book tx tx_small contracts tx_agrees sponge
    · exact table_satisfies book 3 (by decide) strScanStep contracts rfl sponge
    · exact table_satisfies book 4 (by decide) respStep contracts rfl sponge
    · exact val_satisfies book js js_small contracts js_agrees sponge
    · exact null_satisfies book js contracts js_agrees sponge
    · exact true_satisfies book js contracts js_agrees sponge
    · exact false_satisfies book js contracts js_agrees sponge
    · exact num_satisfies book tx (by decide) js contracts rfl js_agrees sponge
    · exact str_satisfies book tx (by decide) js contracts rfl js_agrees sponge
    · exact arr_satisfies book js js_small contracts js_agrees sponge
    · exact obj_satisfies book js js_small contracts js_agrees sponge
    · exact tail_satisfies book js js_small contracts js_agrees sponge
    · exact members_satisfies book tx (by decide) js js_small contracts rfl js_agrees sponge
    · exact sse_satisfies book tx (by decide) js js_small 15 (by decide) contracts rfl rfl rfl sponge
    · exact copy_satisfies book 16 (by decide) contracts rfl sponge
    · exact commit_satisfies book 17 (by decide) contracts rfl rfl sponge
    · exact commitBlock_satisfies book 18 (by decide) contracts rfl sponge hsp
    · exact find_satisfies book 19 (by decide) kMessage hk1.1 hk1.2 contracts rfl sponge
    · exact find_satisfies book 20 (by decide) kModel hk2.1 hk2.2 contracts rfl sponge
    · exact first_satisfies book 21 16 (by decide) (by decide) fkModel contracts
        (hfk fkModel (by simp)) rfl rfl sponge
    · exact find_satisfies book 22 (by decide) kDelta hk3.1 hk3.2 contracts rfl sponge
    · exact find_satisfies book 23 (by decide) kStop hk4.1 hk4.2 contracts rfl sponge
    · exact first_satisfies book 24 16 (by decide) (by decide) fkStop contracts
        (hfk fkStop (by simp)) rfl rfl sponge
    · exact find_satisfies book 25 (by decide) kDelta hk3.1 hk3.2 contracts rfl sponge
    · exact find_satisfies book 26 (by decide) kText hk5.1 hk5.2 contracts rfl sponge
    · exact text_satisfies book 27 16 (by decide) (by decide) fkText contracts
        (hfk fkText (by simp)) rfl rfl sponge
    · exact body_satisfies book 28 ids (by decide) (by decide) revs contracts rfl rfl rfl hag sponge)
    mem rec hsem hentry hok
  rw [hcarry] at h
  exact h

end Stream

/-- Write `witnessed_call_response_stream.sembook` into `outDir` and print each region's size. -/
def emitResponseStreamBook (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  let bytes := encodeSemBook Stream.book
  IO.FS.writeBinFile s!"{outDir}/witnessed_call_response_stream.sembook" bytes
  IO.println s!"SEMBOOK {outDir}/witnessed_call_response_stream.sembook (name={Stream.book.name}, regions={Stream.book.regions.length}, bytes={bytes.size})"
  for r in Stream.book.regions do
    IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, effects={r.effects.length}"

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.Stream.entry_satisfies PanZk.WitnessedCall.Resp.Stream.book_anchors
  PanZk.WitnessedCall.Resp.Stream.book_sound
