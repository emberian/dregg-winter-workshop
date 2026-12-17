import PanZk.WitnessedCall.ResponseStream
import PanZk.WitnessedCall.RequestRegions

/-! # `PanZk.WitnessedCall.ResponseStreamSound` — soundness of the response book

`Stream.book_sound` and `Stream.book_reveals`, over the regions of `ResponseStream.lean` and `ResponseHttp.lean`. -/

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

set_option maxRecDepth 8000 in
/-- **Soundness of the response check.** On any heap, with a sponge whose queries are the
book's sponge or permutation (the relation `trace_sound_real` exports), every run of `resp_check`
on `(ra, pub)` that ends with status `0` has: the plaintext the advice cell `ra` names is one whole
HTTP/1.1 response that the relation's `readResponse` reads with status 200; its body's view as an
event stream (`responseView .eventStream`, each event's JSON read by `readJson`) is an array `xs`
of values with RFC 8259 numbers; the first event with `message.model` has there the value whose
serialization is the run the cell `pub` names, the first event with `delta.stop_reason` likewise
for `pub + 1`, and the concatenated `delta.text` of the events is UTF-8 and its commitment
`valueCommitBytes salt (esc text)` is the four words at the cell `pub + 2` points to (`RevsOk`,
with the salt the body advice names). The heap and the sponge relation are the hypotheses
`prove_sembook_sound` discharges for a verified proof's trace. `hanch` is the book's anchor and
lookup condition: the kernel's decision of it needs more than 12 GB (`peeksChains` compiles every
region; `http_hdr` and `http_chunk` pushed it past the limit), so it is decided by evaluation in the
emitter, which refuses to write the book unless it holds (`emitResponseStreamBook`). -/
theorem book_sound (hanch : checkBookAnchors book 0 = true) (mem : Heap) (sponge : SpongeRel)
    (hsp : ∀ io, sponge io → PanZk.Zkvm.SemVmLinks.SpongeReal 12 0x1F io ∨ PanZk.Zkvm.SemVmLinks.PermReal 12 io)
    (rec : SRec) (hsem : BookSem book mem sponge rec) (hentry : rec.region = 0#64)
    (hcarry : rec.carry = []) (hok : rec.status = 0#64) :
    ∃ (resp : HttpResponse) (xs : JList),
      readResponse (streamBytes mem (mem rec.arg0).1 0 (mem rec.arg0).2.toNat) = some resp ∧
      resp.status = 200 ∧ xs.NumsOk ∧ responseView .eventStream resp.body = some (.arr xs) ∧
      RevsOk mem xs (mem (rec.arg0 + 2#64)).2 rec.arg1 0 revs := by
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
  have h := prove_sembook_sound book 0 hanch sponge contracts (by
    intro src hsrc
    simp only [book, List.mem_cons, List.not_mem_nil, or_false] at hsrc
    rcases hsrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact body_satisfies book 28 ids (by decide) (by decide) revs contracts rfl rfl rfl hag sponge
    · exact hex_satisfies book hexId (by decide) contracts rfl sponge
    · exact hdr_satisfies book tx (by decide) hdrId (by decide) contracts rfl rfl sponge
    · exact chunk_satisfies book tx (by decide) hexId 16 chunkId (by decide) (by decide) (by decide)
        contracts rfl rfl rfl rfl sponge)
    mem rec hsem hentry hok
  rw [hcarry] at h
  exact h

/-- **What a verifier is told, in the relation's terms.** Every run of `resp_check` that ends with
status `0`, read against the values a verifier is shown: the model `vm` and the stop reason `vs`
whose serializations are the runs the cells `pub` and `pub + 1` name, and the 32 commitment bytes
`c` whose little-endian words are the four the cell `pub + 2` points to. Then the plaintext is one
HTTP/1.1 response that `readResponse` reads with status 200, its body's view is the document
`doc`, and the three reveals of the call instance hold of `doc` with the standard primitives
(`RevealHolds realPrimitives`): `message.model` is `vm` in the first event that has it,
`delta.stop_reason` is `vs` in the first event that has it, and the concatenated `delta.text` is
committed to `c` under the salt the body advice names, as a request hole is (`HoleAgrees`).

The hypotheses on `vm`, `vs` and `c` are what binding the public cells to a proof's public output
discharges: the composed call book's root (`certcall-records`) folds those cells into the root a
verifier recomputes from the values it is shown. -/
theorem book_reveals (hanch : checkBookAnchors book 0 = true) (mem : Heap) (sponge : SpongeRel)
    (hsp : ∀ io, sponge io → PanZk.Zkvm.SemVmLinks.SpongeReal 12 0x1F io ∨ PanZk.Zkvm.SemVmLinks.PermReal 12 io)
    (rec : SRec) (hsem : BookSem book mem sponge rec) (hentry : rec.region = 0#64)
    (hcarry : rec.carry = []) (hok : rec.status = 0#64)
    (vm vs : JVal) (hvm : vm.NumsOk) (hvs : vs.NumsOk) (c : Bytes) (hc : c.length = 32) (hcr : ByteRange c)
    (hsm : ser vm = streamBytes mem (mem rec.arg1).1 0 (mem rec.arg1).2.toNat)
    (hss : ser vs = streamBytes mem (mem (rec.arg1 + 1#64)).1 0 (mem (rec.arg1 + 1#64)).2.toNat)
    (hcw : [(mem (mem (rec.arg1 + 2#64)).1).1, (mem (mem (rec.arg1 + 2#64)).1).2,
        (mem ((mem (rec.arg1 + 2#64)).1 + 1#64)).1, (mem ((mem (rec.arg1 + 2#64)).1 + 1#64)).2] = leWords4 c) :
    ∃ (resp : HttpResponse) (doc : JVal),
      readResponse (streamBytes mem (mem rec.arg0).1 0 (mem rec.arg0).2.toNat) = some resp ∧
      resp.status = 200 ∧ responseView .eventStream resp.body = some doc ∧
      ∀ salt, RevealHolds realPrimitives doc salt (.shownFirst [] (keyPath fkModel) vm) ∧
        RevealHolds realPrimitives doc salt (.shownFirst [] (keyPath fkStop) vs) ∧
        RevealHolds realPrimitives doc
          (streamBytes mem (mem ((mem (rec.arg0 + 2#64)).2 + BitVec.ofNat 64 (2 + 2))).2 0 32)
          (.committedText [] (keyPath fkText) c) := by
  obtain ⟨resp, xs, hread, hst, hnums, hview, hrevs⟩ :=
    book_sound hanch mem sponge hsp rec hsem hentry hcarry hok
  simp only [revs, RevsOk, RevOk] at hrevs
  obtain ⟨⟨w1, hw1, hs1⟩, ⟨w2, hw2, hs2⟩, ⟨hu, hb, hw3⟩, _⟩ := hrevs
  simp only [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] at hs1
  refine ⟨resp, _, hread, hst, hview, fun salt => ⟨?_, ?_, ?_⟩⟩
  · exact shownFirst_holds _ xs hnums _ vm w1 hvm hw1 (hs1.trans hsm.symm) salt
  · exact shownFirst_holds _ xs hnums _ vs w2 hvs hw2 (hs2.trans hss.symm) salt
  · have hcw' := hw3.symm.trans (show _ = leWords4 c from hcw)
    have heq := leWords4_inj _ c (valueCommitBytes_length _ _) hc (valueCommitBytes_range _ _) hcr hcw'
    have := committedText_holds xs (keyPath fkText)
      (streamBytes mem (mem ((mem (rec.arg0 + 2#64)).2 + BitVec.ofNat 64 (2 + (0 + 1 + 1)))).2 0 32) hu hb
    rw [heq] at this
    exact this

end Stream

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.Stream.book_sound
  PanZk.WitnessedCall.Resp.Stream.book_reveals
