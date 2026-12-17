import PanZk.WitnessedCall.ResponseStream
import PanZk.WitnessedCall.RequestRegions

/-! # `PanZk.WitnessedCall.ResponseStreamSound` — the response regions together

`srcs_satisfy`: every response region satisfies its contract in any book whose table agrees with
them (`StreamIds.Agrees`), so a book that holds them discharges their part of
`prove_sembook_sound`. `reveals_of_entry`: what a run of `resp_check` says in the relation's
terms, against the values a verifier is shown. -/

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

theorem keys_ok : ∀ k ∈ [kMessage, kModel, kDelta, kStop, kText],
    ConstOk false (esc k) ∧ (esc k).length < 2 ^ 32 := by decide +kernel

set_option maxRecDepth 8000 in
/-- **The response regions satisfy their contracts** in any book whose contract table agrees with
them at the ids `s` names (the string regions and the value commitment they share are the book's
own and proved there). -/
theorem srcs_satisfy (book : SemBook) (s : StreamIds) (hs : s.Small) (C : BookContracts book)
    (hC : s.Agrees C) (sponge : SpongeRel) :
    ∀ src ∈ s.srcs, RegionSatisfiesContract book sponge C src := by
  have hk := keys_ok
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
  obtain ⟨hk1, hk2, hk3, hk4, hk5⟩ := hk
  obtain ⟨htx, hcm, hb⟩ := hs
  have hjs : s.js.Small := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [StreamIds.js] <;> omega
  have hfk : ∀ fk ∈ [s.fkModel, s.fkStop, s.fkText], ∀ p ∈ fk, p.1 < 2 ^ 64 ∧ C p.1 = findC p.2 := by
    intro fk hfk p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfk
    rcases hfk with rfl | rfl | rfl <;>
      (simp only [StreamIds.fkModel, StreamIds.fkStop, StreamIds.fkText, List.mem_cons, List.not_mem_nil,
          or_false] at hp
       rcases hp with rfl | rfl
       · exact ⟨by omega, by first | exact hC.fMessage | exact hC.fDelta1 | exact hC.fDelta2⟩
       · exact ⟨by omega, by first | exact hC.fModel | exact hC.fStop | exact hC.fText⟩)
  have hag : ∀ r ∈ s.revs, RevAgrees C r := by
    intro r hr
    simp only [StreamIds.revs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨by unfold StreamIds.firstModel; omega, hC.firstModel⟩
    · exact ⟨by unfold StreamIds.firstStop; omega, hC.firstStop⟩
    · exact ⟨by unfold StreamIds.textId; omega, hC.text⟩
  have hb64 : s.base + 29 < 2 ^ 64 := by omega
  intro src hsrc
  simp only [StreamIds.srcs, List.mem_cons, List.not_mem_nil, or_false] at hsrc
  rcases hsrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact entry_satisfies book s ⟨htx, hcm, hb⟩ C hC sponge
  · exact table_satisfies book s.table2 (by unfold StreamIds.table2; omega) respStep C hC.table2 sponge
  · exact val_satisfies book s.js hjs C hC.js sponge
  · exact null_satisfies book s.js C hC.js sponge
  · exact true_satisfies book s.js C hC.js sponge
  · exact false_satisfies book s.js C hC.js sponge
  · exact num_satisfies book s.tx htx.1 s.js C hC.tx.1 hC.js sponge
  · exact str_satisfies book s.tx htx.1 s.js C hC.tx.1 hC.js sponge
  · exact arr_satisfies book s.js hjs C hC.js sponge
  · exact obj_satisfies book s.js hjs C hC.js sponge
  · exact tail_satisfies book s.js hjs C hC.js sponge
  · exact members_satisfies book s.tx htx.1 s.js hjs C hC.tx.1 hC.js sponge
  · exact sse_satisfies book s.tx htx.1 s.js hjs s.lexId (by unfold StreamIds.lexId; omega) s.body.sse
      (by simp only [StreamIds.body]; omega) C hC.tx.1 hC.js.1 hC.lex hC.sse sponge
  · exact copy_satisfies book s.body.copy (by simp only [StreamIds.body]; omega) C hC.copy sponge
  · exact find_satisfies book _ (by omega) kMessage hk1.1 hk1.2 C hC.fMessage sponge
  · exact find_satisfies book _ (by omega) kModel hk2.1 hk2.2 C hC.fModel sponge
  · exact first_satisfies book _ _ (by unfold StreamIds.firstModel; omega) (by simp only [StreamIds.body]; omega)
      s.fkModel C (hfk _ (by simp)) hC.firstModel hC.copy sponge
  · exact find_satisfies book _ (by omega) kDelta hk3.1 hk3.2 C hC.fDelta1 sponge
  · exact find_satisfies book _ (by omega) kStop hk4.1 hk4.2 C hC.fStop sponge
  · exact first_satisfies book _ _ (by unfold StreamIds.firstStop; omega) (by simp only [StreamIds.body]; omega)
      s.fkStop C (hfk _ (by simp)) hC.firstStop hC.copy sponge
  · exact find_satisfies book _ (by omega) kDelta hk3.1 hk3.2 C hC.fDelta2 sponge
  · exact find_satisfies book _ (by omega) kText hk5.1 hk5.2 C hC.fText sponge
  · exact text_satisfies book _ _ (by unfold StreamIds.textId; omega) (by simp only [StreamIds.body]; omega)
      s.fkText C (hfk _ (by simp)) hC.text hC.copy sponge
  · exact body_satisfies book s.bodyId s.body (by simp only [StreamIds.body]; omega)
      (by simp only [StreamIds.body]; omega) s.revs C hC.body hC.sse hC.commit hag sponge
  · exact hex_satisfies book s.hexId (by unfold StreamIds.hexId; omega) C hC.hex sponge
  · exact hdr_satisfies book s.tx htx.1 s.hdrId (by unfold StreamIds.hdrId; omega) C hC.tx.1 hC.hdr sponge
  · exact chunk_satisfies book s.tx htx.1 s.hexId s.body.copy s.chunkId (by unfold StreamIds.hexId; omega)
      (by simp only [StreamIds.body]; omega) (by unfold StreamIds.chunkId; omega) C hC.tx.1 hC.hex hC.copy
      hC.chunk sponge
  · exact lex_satisfies book s.cpId s.lexId (by unfold StreamIds.cpId; omega) (by unfold StreamIds.lexId; omega)
      C hC.cp hC.lex sponge
  · exact cp_satisfies book s.cpId C hC.cp sponge

/-- **What a run of `resp_check` tells a verifier, in the relation's terms.** From `entryC` (a
status-0 run of `resp_check` on `(ra, pub)`) and the two tables (anchored by the book's entry), read against the values a verifier is shown: the
model `vm` and the stop reason `vs` whose serializations are the runs the cells `pub` and `pub + 1`
name, and the 32 commitment bytes `c` whose little-endian words are the four the cell `pub + 2`
points to. Then the plaintext is one HTTP/1.1 response that `readResponse` reads with status 200,
its body's view is the document `doc`, and the three reveals hold of `doc` with the standard
primitives (`RevealHolds realPrimitives`): `message.model` is `vm` in the first event that has it,
`delta.stop_reason` is `vs` in the first event that has it, and the concatenated `delta.text` is
committed to `c` under the salt the body advice names, as a request hole is (`HoleAgrees`).

`hsm`, `hss` and `hcw` are what the call book's root discharges: `call_root` folds the shown
values' commitments and the committed text's words into the root a verifier recomputes from the
values it is shown (`CallSound`). -/
theorem reveals_of_entry (s : StreamIds) (mem : Heap) (ra pub ret : BitVec 64) (h : entryC s mem ra pub [] ret)
    (htab : TableOk mem 0#64) (htab2 : TableFor respStep mem table2Base)
    (vm vs : JVal) (hvm : vm.NumsOk) (hvs : vs.NumsOk) (c : Bytes) (hc : c.length = 32) (hcr : ByteRange c)
    (hsm : ser vm = streamBytes mem (mem pub).1 0 (mem pub).2.toNat)
    (hss : ser vs = streamBytes mem (mem (pub + 1#64)).1 0 (mem (pub + 1#64)).2.toNat)
    (hcw : [(mem (mem (pub + 2#64)).1).1, (mem (mem (pub + 2#64)).1).2,
        (mem ((mem (pub + 2#64)).1 + 1#64)).1, (mem ((mem (pub + 2#64)).1 + 1#64)).2] = leWords4 c) :
    ∃ (resp : HttpResponse) (doc : JVal),
      readResponse (streamBytes mem (mem ra).1 0 (mem ra).2.toNat) = some resp ∧
      resp.status = 200 ∧ responseView .eventStream resp.body = some doc ∧
      ∀ salt, RevealHolds realPrimitives doc salt (.shownFirst [] pathModel vm) ∧
        RevealHolds realPrimitives doc salt (.shownFirst [] pathStop vs) ∧
        RevealHolds realPrimitives doc
          (streamBytes mem (mem ((mem (ra + 2#64)).2 + BitVec.ofNat 64 (2 + 2))).2 0 32)
          (.committedText [] pathText c) := by
  obtain ⟨resp, hread, hst, xs, hnums, hview, hrevs⟩ := h htab htab2
  simp only [StreamIds.revs, RevsOk, RevOk] at hrevs
  obtain ⟨⟨w1, hw1, hs1⟩, ⟨w2, hw2, hs2⟩, ⟨hu, hb, hw3⟩, _⟩ := hrevs
  simp only [BitVec.add_zero] at hs1
  refine ⟨resp, _, hread, hst, hview, fun salt => ⟨?_, ?_, ?_⟩⟩
  · exact shownFirst_holds _ xs hnums _ vm w1 hvm hw1 (hs1.trans hsm.symm) salt
  · exact shownFirst_holds _ xs hnums _ vs w2 hvs hw2 (hs2.trans hss.symm) salt
  · have hcw' := hw3.symm.trans (show _ = leWords4 c from hcw)
    have heq := leWords4_inj _ c (valueCommitBytes_length _ _) hc (valueCommitBytes_range _ _) hcr hcw'
    have := committedText_holds xs (keyPath s.fkText)
      (streamBytes mem (mem ((mem (ra + 2#64)).2 + BitVec.ofNat 64 (2 + (0 + 1 + 1)))).2 0 32)
      (streamBytes_length _ _ _ _) hu hb
    rw [heq] at this
    exact this

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.srcs_satisfy PanZk.WitnessedCall.Resp.reveals_of_entry
