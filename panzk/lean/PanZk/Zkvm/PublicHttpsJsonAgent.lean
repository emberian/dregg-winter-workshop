-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilBookFacts
import PanZk.Zkvm.SovereignBook.Contracts
import PanZk.Zkvm.PublicHttpsQuorumReloc
import PanZk.Zkvm.PublicHttpsRecordReloc
import PanZk.Zkvm.PublicHttpsJsonTrace
import PanZk.Zkvm.PublicHttpsHead
import PanZk.Zkvm.PublicHttpsHeadRun
import PanZk.WitnessedCall.RecordContracts
import PanZk.Zkvm.PublicHttpsJsonFinal
import PanZk.Zkvm.PublicHttpsJsonRun

/-! # The agent's JSON reader and letter words

The agent's quota counts the length word. The capture length still
describes the whole value when this quota is zero.
-/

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

/-- The immutable header at the end of the agent call. The path length
comes from the public call block, the byte length from the JSON arguments,
and the word limit from the agent's template. -/
theorem agent_final (hs : IsComp H Q sp) (hd : BookSem book mem sp r)
    (hr : r.region = 28#64) (ok : r.status = 0#64) {base : Word} {acc : Dg}
    (args : r.carry = initialCarry base (cellD mem cJsonArg).a (cellD mem (cCall 4)).c
      (if (cellD mem (cT 1)).c = 0#64 then 0#64 else 1#64)
      (cellD mem (cT 1)).c (cellD mem cJsonArg).b acc) :
    ∃ f, BookSem book mem sp f ∧ f.region = 28#64 ∧ f.status = 0#64 ∧
      f.arg0 = r.arg1 ∧ f.arg1 = r.arg1 ∧ f.carry.getD 0 0#64 = base ∧
      f.carry.getD 5 0#64 = (cellD mem cJsonArg).a ∧
      f.carry.getD 6 0#64 = (cellD mem (cCall 4)).c ∧
      f.carry.getD 15 0#64 = (cellD mem (cT 1)).c ∧
      f.carry.getD 16 0#64 = (cellD mem cJsonArg).b ∧
      EndCheck H Q (cellD mem cWordsDg) (f.carry.getD 1 0#64) (f.carry.getD 3 0#64)
        (f.carry.getD 10 0#64) (f.carry.getD 12 0#64) (f.carry.getD 13 0#64)
        (f.carry.getD 14 0#64) (cellD mem (cT 1)).c (cellD mem cJsonArg).b
        (dgAt f.carry 17) (f.carry.getD 21 0#64) :=
  final_initial (agentFulfil_hasPublicHttps quorum_moves record_moves) hs hd hr ok args

/-- Express the result with the same natural-number words and `wordsD`
that the agent uses for its letter. No positivity premise on the quota. -/
theorem agent_words {raw : Bytes} {len room : Word}
    (cap : Captured H Q len room (cellD mem cWordsDg) raw) :
    let ws := (raw.length :: (allWords raw).map BitVec.toNat).take room.toNat
    raw.length = len.toNat ∧ ByteRange raw ∧
      cellD mem cWordsDg = wordsD H ws ∧ ChainIn H Q Dg.zero (ws.map (numD · 0 0 0)) := by
  obtain ⟨size, range, digest, asked⟩ := cap
  have eq : ((raw.length :: (allWords raw).map BitVec.toNat).take room.toNat).map
      (numD · 0 0 0) = blocks room (len :: allWords raw) := by
    rw [size]
    change (((len :: allWords raw).map BitVec.toNat).take room.toNat).map (numD · 0 0 0) = _
    simp only [blocks, List.map_take, List.map_map, Function.comp_def, numD, w64,
      BitVec.ofNat_toNat] <;> rfl
  refine ⟨size, range, ?_, ?_⟩
  · unfold wordsD
    rwa [eq]
  · rwa [eq]

/-- A root scalar finishing on the actual EOF lane of the agent book.
Its accepting DFA state and any final query are obtained from that run. -/
theorem agent_scalar_end (hs : IsComp H Q sp) (hd : BookSem book mem sp r)
    (hr : r.region = 28#64) (ok : r.status = 0#64) (eof : r.arg0 = r.arg1)
    (busy : r.carry.getD 10 0#64 = 1#64) {raw : Bytes}
    (pref : ScalarPrefix (r.carry.getD 21 0#64).toNat raw)
    (pack : Packing H Q (r.carry.getD 16 0#64) (r.carry.getD 15 0#64)
      (r.carry.getD 12 0#64) (r.carry.getD 13 0#64) (r.carry.getD 14 0#64)
      (dgAt r.carry 17) raw) :
    let ws := (raw.length :: (allWords raw).map BitVec.toNat).take (r.carry.getD 15 0#64).toNat
    (∃ v, readJson raw = some v) ∧ raw.length = (r.carry.getD 16 0#64).toNat ∧ ByteRange raw ∧
      cellD mem cWordsDg = wordsD H ws ∧ ChainIn H Q Dg.zero (ws.map (numD · 0 0 0)) := by
  obtain ⟨parsed, out⟩ := finish_root_scalar (agentFulfil_hasPublicHttps quorum_moves record_moves)
    hs hd hr ok eof busy pref pack
  exact ⟨parsed, agent_words (len := r.carry.getD 16 0#64) (room := r.carry.getD 15 0#64)
    (raw := raw) out⟩

#assert_std_axioms agent_final agent_words agent_scalar_end
#print axioms agent_final
#print axioms agent_scalar_end

/-- An accepted agent call from the end of the HTTP header gives an
interval in the body and the actual letter digest of that interval.
The initial length block and quota come from the existing caller. -/
theorem agent_interval (hs : IsComp H Q sp) (hd : BookSem book mem sp r)
    (hr : r.region = 28#64) (ok : r.status = 0#64) {base : Word} {acc : Dg}
    (args : r.carry = initialCarry base (cellD mem cJsonArg).a (cellD mem (cCall 4)).c
      (if (cellD mem (cT 1)).c = 0#64 then 0#64 else 1#64)
      (cellD mem (cT 1)).c (cellD mem cJsonArg).b acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat)
    (init : if (cellD mem (cT 1)).c = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨(cellD mem cJsonArg).b, 0#64, 0#64, 0#64⟩ ∧
      Q Dg.zero ⟨(cellD mem cJsonArg).b, 0#64, 0#64, 0#64⟩) :
    ∃ raw before after : Bytes,
      streamBytes mem base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat) = before ++ raw ++ after ∧
      raw ≠ [] ∧ StartWitness (AtToken mem (OnRun book mem sp r))
        (r.arg1, base, (cellD mem cJsonArg).a, (cellD mem (cCall 4)).c,
          (cellD mem (cT 1)).c, (cellD mem cJsonArg).b) (r.arg0.toNat + before.length) ∧
      (let ws := (raw.length :: (allWords raw).map BitVec.toNat).take (cellD mem (cT 1)).c.toNat
       raw.length = (cellD mem cJsonArg).b.toNat ∧ ByteRange raw ∧
         cellD mem cWordsDg = wordsD H ws ∧ ChainIn H Q Dg.zero (ws.map (numD · 0 0 0))) := by
  obtain ⟨raw, l, t, eq, ne, start, output⟩ := traced_of_run
    (agentFulfil_hasPublicHttps quorum_moves record_moves) hs hd hr ok args bound rfl init
  exact ⟨raw, l, t, eq, ne, start, agent_words (raw := raw) (len := (cellD mem cJsonArg).b)
    (room := (cellD mem (cT 1)).c) output⟩

#assert_std_axioms agent_interval
#print axioms agent_interval


/-- The two consecutive calls of the fulfilment entry. The response
offset and size use words 15 and 16 of the agent's own advice. The
successful HTTP call supplies the bound for the JSON call. -/
theorem agent_response (hs : IsComp H Q sp)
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
  rw [last] at eq start
  exact ⟨resp, raw, l, t, parsed, status, body.trans eq, ne, start, out⟩

#assert_std_axioms agent_response
#print axioms agent_response

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
