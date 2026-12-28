-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.BookFacts
import PanZk.Zkvm.DirectoryWebAttestedChild.Endpoint
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonChallenge
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonLocated
import PanZk.Zkvm.DirectoryWebAttestedChild.Value
import PanZk.Zkvm.PublicHttpsHead
import PanZk.Zkvm.PublicHttpsHeadRun
import PanZk.Zkvm.PublicHttpsJsonEmit
import PanZk.Zkvm.PublicHttpsJsonFinal
import PanZk.Zkvm.PublicHttpsJsonRun

/-! # Region 28 at the directory entry

The final invocation still names the unique segment checked by the entry.
The HTTP result supplies the offset bound for reading the first body byte.
The output lemma consumes the scanner's capture invariant and the two
lexical facts separately. It does not assume the reader contract.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json
open PanZk.WitnessedCall (Bytes PathSeg JObj JVal jsonLex ser isWs readJson readResponse)
open PanZk.WitnessedCall.Text (streamBytes)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {mem : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {pre cfg : Dg}
  {ret : Word} {v : WebVals}

/-- Both endpoints of the actual scan. The HTTP call and the checked
initial digest come from `WebEntryFacts`. No input path, path length,
word limit, value length or digest cell is chosen by the theorem user. -/
theorem WebEntryFacts.json_lanes (facts : WebEntryFacts sp H Q mem pre cfg ret v)
    (hs : IsComp H Q sp) :
    ∃ (bs : Word) (f : SRec),
      PublicHttps.Head.Parsed mem (v.x 69 + v.loc 1) (v.loc 2) bs ∧
      (∃ b rest, streamBytes mem (v.x 69 + v.loc 1) bs.toNat ((v.loc 2).toNat - bs.toNat) =
          b :: rest ∧ (isWs b = true ∨ b = 123 ∨ b = 91 ∨ b = 34 ∨ ScalarPrefix (initial b) [b])) ∧
      Packing H Q 66#64 10#64 0#64 0#64 1#64 v.acc0 [] ∧
      BookSem directoryWebChildBook mem sp f ∧ f.region = 28#64 ∧ f.status = 0#64 ∧
      f.arg0 = v.loc 2 ∧ f.arg1 = v.loc 2 ∧ f.carry.getD 0 0#64 = v.x 69 + v.loc 1 ∧
      (∀ path : List PathSeg,
        (path.length = (f.carry.getD 6 0#64).toNat ∧ PathAt mem (f.carry.getD 5 0#64) path) ↔
          path = [.key (endpoint (originAt mem v) (handleAt mem v)).field]) ∧
      f.carry.getD 15 0#64 = 10#64 ∧ f.carry.getD 16 0#64 = 66#64 ∧
      EndCheck H Q (recAt mem (w64 cWebWords)) (f.carry.getD 1 0#64)
        (f.carry.getD 3 0#64) (f.carry.getD 10 0#64) (f.carry.getD 12 0#64)
        (f.carry.getD 13 0#64) (f.carry.getD 14 0#64) 10#64 66#64
        (dgAt f.carry 17) (f.carry.getD 21 0#64) := by
  obtain ⟨bs, rj, ⟨_, _, head⟩, ⟨fi, fo, scan⟩⟩ := facts.read
  have parsed := PublicHttps.Head.runC_parsed (PublicHttps.Head.book_run directoryWebChild_has
    head rfl rfl) rfl rfl rfl
  let r : SRec := ⟨28#64, bs, v.loc 2, fi, rj, fo, 0#64,
    initialCarry (v.x 69 + v.loc 1) (v.x 75) 1#64 1#64 10#64 66#64 v.acc0⟩
  have args : r.carry = initialCarry (v.x 69 + v.loc 1) (v.x 75) 1#64 1#64 10#64 66#64 v.acc0 := rfl
  obtain ⟨f, run, reg, status, a, z, base, ptr, len, room, size, done⟩ :=
    final_initial directoryWebChild_has hs (r := r) scan rfl rfl args
  refine ⟨bs, f, parsed, ?_, Packing.start rfl facts.acc0, run, reg, status,
    a, z, base, ?_, room, size, done⟩
  · exact (entry_of_run directoryWebChild_has hs (r := r) scan rfl rfl parsed.1 args rfl facts.acc0).2
  · intro path
    rw [ptr, len]
    exact ⟨fun h => PathAt.unique h.2 facts.path h.1, fun eq => by rw [eq]; exact ⟨rfl, facts.path⟩⟩

/-- The length and all nine data words are exactly the input of
`WebEntryFacts.value_eq`, including the partial ninth word. -/
theorem capture_blocks (raw : Bytes) :
    blocks 10#64 (66#64 :: allWords raw) = jsonBlocks raw := rfl

/-- Close the strict reading and identify the quoted challenge once a
capture has been related to the first matching field. No injectivity
assumption is made about the compression function. -/
theorem WebEntryFacts.json_result (facts : WebEntryFacts sp H Q mem pre cfg ret v)
    {body raw : Bytes} {obj : JObj} {val : JVal}
    (cap : Captured H Q 66#64 10#64 (recAt mem (w64 cWebWords)) raw)
    (hit : FirstField (endpoint (originAt mem v) (handleAt mem v)).field val obj)
    (doc : obj.NumsOk) (whole : jsonLex body = some (ser (.obj obj)))
    (piece : jsonLex raw = some (ser val)) :
    Book.Broken H Q ∨ strictReading.value body
      [.key (endpoint (originAt mem v) (handleAt mem v)).field] (challengeRaw v.stmt) := by
  obtain ⟨len, bytes, digest, asked⟩ := cap
  rcases facts.value_eq (raw := raw) len bytes digest asked with bad | eq
  · exact .inl bad
  · rw [← eq]
    exact .inr (hit.strict doc whole piece)

#assert_std_axioms WebEntryFacts.json_lanes capture_blocks WebEntryFacts.json_result
#print axioms WebEntryFacts.json_lanes
#print axioms WebEntryFacts.json_result

/-- The checked response body contains this exact quoted challenge.
The interval comes from the reader's own emitted bytes. The compression
alternative uses the actual queries. Locating the interval in the full
JSON parse is a separate obligation. -/
theorem WebEntryFacts.challenge_interval (facts : WebEntryFacts sp H Q mem pre cfg ret v)
    (hs : IsComp H Q sp) :
    Book.Broken H Q ∨
    ∃ bs : Word, ∃ resp, ∃ r : SRec, ∃ before after : Bytes,
      readResponse (streamBytes mem (v.x 69 + v.loc 1) 0 (v.loc 2).toNat) = some resp ∧
      resp.status = 200 ∧
      resp.body = streamBytes mem (v.x 69 + v.loc 1) bs.toNat ((v.loc 2).toNat - bs.toNat) ∧
      BookSem directoryWebChildBook mem sp r ∧ r.region = 28#64 ∧ r.status = 0#64 ∧
      r.arg0 = bs ∧ r.arg1 = v.loc 2 ∧
      r.carry = initialCarry (v.x 69 + v.loc 1) (v.x 75) 1#64 1#64 10#64 66#64 v.acc0 ∧
      StartWitness (AtToken mem (OnRun directoryWebChildBook mem sp r))
        (v.loc 2, v.x 69 + v.loc 1, v.x 75, 1#64, 10#64, 66#64)
        (bs.toNat + before.length) ∧
      resp.body = before ++ challengeRaw v.stmt ++ after ∧
      readJson (challengeRaw v.stmt) =
        some (.str (hexBytes (DirectoryEditChild.dgBytes (challengeDigest v.stmt)))) ∧
      PathAt mem (v.x 75) [.key (endpoint (originAt mem v) (handleAt mem v)).field] ∧
      recAt mem (w64 cWebWords) = chain H (jsonBlocks (challengeRaw v.stmt)) ∧
      ChainIn H Q Dg.zero (jsonBlocks (challengeRaw v.stmt)) ∧
      (∀ obj : JObj, FirstField (endpoint (originAt mem v) (handleAt mem v)).field
          (.str (hexBytes (DirectoryEditChild.dgBytes (challengeDigest v.stmt)))) obj →
        obj.NumsOk → jsonLex resp.body = some (ser (.obj obj)) →
        jsonAtPathBoundedC strictReading H Q mem r.arg0 r.arg1 r.carry r.ret) := by
  obtain ⟨bs, rj, ⟨_, _, head⟩, ⟨fi, fo, scan⟩⟩ := facts.read
  obtain ⟨bound, resp, parsed, status, _, body⟩ :=
    PublicHttps.Head.runC_parsed (PublicHttps.Head.book_run directoryWebChild_has head rfl rfl)
      rfl rfl rfl
  let r : SRec := ⟨28#64, bs, v.loc 2, fi, rj, fo, 0#64,
    initialCarry (v.x 69 + v.loc 1) (v.x 75) 1#64 1#64 10#64 66#64 v.acc0⟩
  obtain ⟨raw, l, t, eq, start, _, ⟨len, bytes, digest, asked⟩, close⟩ :=
    jsonExtractProg_receipt directoryWebChild_has hs (r := r) scan rfl rfl
      (base := v.x 69 + v.loc 1) (p := v.x 75) (acc := v.acc0) rfl bound facts.path facts.acc0
  rcases facts.value_eq (raw := raw) len bytes digest asked with bad | same
  · exact .inl bad
  · subst raw
    refine .inr ⟨bs, resp, r, l, t, parsed, status, body, scan, rfl, rfl, rfl, rfl, rfl,
      start, body.trans eq, read_challenge _,
      facts.path, digest, asked, ?_⟩
    intro obj hit ok lex
    rw [body] at lex
    refine close obj _ hit ok lex ?_
    rw [challenge_serialized]
    exact PanZk.WitnessedCall.jsonLex_ser _ True.intro

#assert_std_axioms WebEntryFacts.challenge_interval
#print axioms WebEntryFacts.challenge_interval

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
