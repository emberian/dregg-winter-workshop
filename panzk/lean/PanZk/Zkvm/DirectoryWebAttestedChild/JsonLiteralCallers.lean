-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonSelected
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonResult
import PanZk.Zkvm.PublicHttpsJsonAgent

/-! # First literal key selection at the web and fulfilment entries

The web entry pins one object key. The agent chooses its own path.
The single-key conclusion for the agent is quantified over the keys
actually encoded there, preserving the unconditional interval and word
statements for all path lengths.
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


/-- The name next to the checked challenge uses the bytes pinned by this entry. -/
theorem WebEntryFacts.challenge_literal (facts : WebEntryFacts sp H Q mem pre cfg ret v)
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
      LiteralField (endpoint (originAt mem v) (handleAt mem v)).field before ∧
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
  rcases facts.challenge_interval hs with bad | hit
  · exact .inl bad
  obtain ⟨bs, resp, r, l, t, parsed, good, body, run, reg, ok, pos, last, args, start,
    eq, quoted, path, digest, asked, close⟩ := hit
  refine .inr ⟨bs, resp, r, l, t, parsed, good, body, run, reg, ok, pos, last, args, start,
    ?_, eq, quoted, path, digest, asked, close⟩
  have original := start
  rw [← pos, ← last] at start
  obtain ⟨x, _, _, _, head, ix, lt, _⟩ := start
  have same : x.arg1 = r.arg1 := congrArg Prod.fst head
  have bound : r.arg0.toNat ≤ r.arg1.toNat := by rw [same] at lt; omega
  apply literalFieldOfStart directoryWebChild_has hs (r := r) args bound path.1
    (t := challengeRaw v.stmt ++ t)
  · have h : cur r 0 = v.x 69 + v.loc 1 := by unfold cur; rw [args]; rfl
    rw [remaining, h, pos, last, ← body, eq, List.append_assoc]
  · rw [pos, last]
    exact original

#assert_std_axioms WebEntryFacts.challenge_literal
#print axioms WebEntryFacts.challenge_literal

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp Dg dgAt w64 ChainIn)
open PanZk.Zkvm.SolanaSquared.Sovereign (numD wordsD)
open PanZk.Zkvm.SolanaSquared.Sovereign.Book (cellD)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall (Bytes ByteRange readJson readResponse)
open PanZk.WitnessedCall.RecordBook (adviceWord)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.WitnessedCall.Text (streamBytes)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {H : Comp} {Q : Asked} {mem : Heap} {sp : SpongeRel} {r : SRec}


open PanZk.Zkvm.SolanaSquared.DirectoryWebChild (LiteralField PathAt literalFieldOfStart)

/-- An agent response with the same bytes, quota and query chain as the
actual agent receipt. No choice of single-key path is presumed. -/
theorem agent_response_literal (hs : IsComp H Q sp)
    (hd : BookSem book mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    {acc : Dg}
    (init : if (cellD mem (cT 1)).c = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨(cellD mem cJsonArg).b, 0#64, 0#64, 0#64⟩ ∧
      Q Dg.zero ⟨(cellD mem cJsonArg).b, 0#64, 0#64, 0#64⟩) :
    let f := cellD mem cFulfil
    let w := adviceWord (shifted mem f.b) (cellD mem cJsonArg).c
    let base := f.b + w 15
    r.arg1 = w 16 →
    (∃ fi fo, BookSem book mem sp
      ⟨27#64, 0#64, w 16, fi, r.arg0, fo, 0#64, [base, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]⟩) →
    r.carry = initialCarry base (cellD mem cJsonArg).a (cellD mem (cCall 4)).c
      (if (cellD mem (cT 1)).c = 0#64 then 0#64 else 1#64)
      (cellD mem (cT 1)).c (cellD mem cJsonArg).b acc →
    ∃ resp, ∃ raw before after : Bytes,
      readResponse (streamBytes mem base 0 (w 16).toNat) = some resp ∧
      resp.status = 200 ∧ resp.body = before ++ raw ++ after ∧
      raw ≠ [] ∧ StartWitness (AtToken mem (OnRun book mem sp r))
        (w 16, base, (cellD mem cJsonArg).a, (cellD mem (cCall 4)).c,
          (cellD mem (cT 1)).c, (cellD mem cJsonArg).b) (r.arg0.toNat + before.length) ∧
      (∀ k : Bytes, (cellD mem (cCall 4)).c = 1#64 →
        PathAt mem (cellD mem cJsonArg).a [.key k] → LiteralField k before) ∧
      (let ws := (raw.length :: (allWords raw).map BitVec.toNat).take (cellD mem (cT 1)).c.toNat
       raw.length = (cellD mem cJsonArg).b.toNat ∧ ByteRange raw ∧
         cellD mem cWordsDg = wordsD H ws ∧ ChainIn H Q Dg.zero (ws.map (numD · 0 0 0))) := by
  intro f w base last heads args
  obtain ⟨fi, fo, head⟩ := heads
  obtain ⟨bound, resp, parsed, status, _, body⟩ :=
    Head.runC_parsed (Head.book_run (agentFulfil_hasPublicHttps quorum_moves record_moves)
      head rfl rfl) rfl rfl rfl
  obtain ⟨raw, l, t, eq, ne, start, out⟩ :=
    agent_interval hs hd hr ok (base := base) (acc := acc) args (by rw [last]; exact bound) init
  have h : ∀ k : Bytes, (cellD mem (cCall 4)).c = 1#64 →
      PathAt mem (cellD mem cJsonArg).a [.key k] → LiteralField k l := by
    intro k n path
    rw [n] at args start
    refine literalFieldOfStart (agentFulfil_hasPublicHttps quorum_moves record_moves)
      hs (r := r) args (by rw [last]; exact bound) path.1 (t := raw ++ t) ?_ start
    have ptr : cur r 0 = base := by unfold cur; rw [args]; rfl
    rw [remaining, ptr, eq, List.append_assoc]
  rw [last] at eq start
  exact ⟨resp, raw, l, t, parsed, status, body.trans eq, ne, start, h, out⟩

#assert_std_axioms agent_response_literal
#print axioms agent_response_literal

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
