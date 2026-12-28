-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonParsedField
import PanZk.Zkvm.PublicHttpsJsonAgent

/-! # The agent's actual HTTP response and JSON word receipt -/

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


open PanZk.Zkvm.SolanaSquared.DirectoryWebChild (PathAt strictSelected)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (strictReading)

/-- An agent response with the same bytes, quota and query chain as the
actual agent receipt. No choice of single-key path is presumed. -/
theorem agent_response_strict (hs : IsComp H Q sp)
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
      ((w 16).toNat < 2^32 → ∀ k : Bytes, (cellD mem (cCall 4)).c = 1#64 →
        PathAt mem (cellD mem cJsonArg).a [.key k] → strictReading.value resp.body [.key k] raw) ∧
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
  have h : (w 16).toNat < 2^32 → ∀ k : Bytes, (cellD mem (cCall 4)).c = 1#64 →
      PathAt mem (cellD mem cJsonArg).a [.key k] → strictReading.value resp.body [.key k] raw := by
    intro small k n path
    rw [n] at args start
    have low : r.arg0.toNat ≤ r.arg1.toNat := by rw [last]; exact bound
    have hi : r.arg1.toNat < 2^32 := by rw [last]; exact small
    obtain ⟨obj, v, hit, doc, whole, piece⟩ :=
      strictSelected (agentFulfil_hasPublicHttps quorum_moves record_moves)
        hs (r := r) args low hi path.1 eq out.1 start
    rw [← eq, last] at whole
    rw [body]
    exact hit.strict doc whole piece
  rw [last] at eq start
  exact ⟨resp, raw, l, t, parsed, status, body.trans eq, ne, start, h, out⟩

#assert_std_axioms agent_response_strict
#print axioms agent_response_strict

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
