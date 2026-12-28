-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilJson
import PanZk.Zkvm.PublicHttpsStreamLength
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonAgentSound

/-! # The selected JSON field in an agent fulfilment

The authenticated record list bounds the scanner's array indices. The
HTTP and JSON calls come from the same entry. The agent may request
other paths, so only the first-field clause specializes to one key.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook (IsPerm)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp)
open PanZk.Zkvm.SolanaSquared.Sovereign.Book (cellD WordsIn)
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json (allWords agent_response_strict)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (strictReading)
open PanZk.Zkvm.SolanaSquared.DirectoryWebChild (PathAt)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.WitnessedCall.RecordBook (adviceWord)
open PanZk.WitnessedCall.Text (streamBytes)
open PanZk.WitnessedCall (Bytes ByteRange readResponse)

set_option autoImplicit false
set_option maxRecDepth 8192

variable {sp : SpongeRel} {H : Comp} {Q : Asked} {mem : Heap} {r : SRec}

theorem entry_response_length (hp : IsPerm sp) (hs : IsComp H Q sp)
    (run : BookSem book mem sp r) (hr : r.region = 0#64) (ok : r.status = 0#64) :
    let f := cellD mem cFulfil
    let w := adviceWord (shifted mem f.b) (cellD mem cJsonArg).c
    (w 16).toNat < 2^32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ho, size, _, ha, _⟩ := entry_http hp hs run hr ok
  obtain ⟨_, ⟨_, count⟩, _⟩ := responseCalls_of_run hp run hr ok
  have bound := PublicHttps.appStream_length_le ho ha
  simp only [streamBytes, List.length_map, List.length_range, size] at bound
  dsimp only
  omega

/-- The exact nonempty response interval, including its checked length,
first-key lookup and the quota-limited word commitment for that same raw
value. In particular a zero quota still requires successful selection. -/
theorem entry_json_strict (hp : IsPerm sp) (hs : IsComp H Q sp)
    (run : BookSem book mem sp r) (hr : r.region = 0#64) (ok : r.status = 0#64) :
    let f := cellD mem cFulfil
    let w := adviceWord (shifted mem f.b) (cellD mem cJsonArg).c
    ∃ resp, ∃ raw before after : Bytes,
      readResponse (streamBytes mem (f.b + w 15) 0 (w 16).toNat) = some resp ∧
      resp.status = 200 ∧ resp.body = before ++ raw ++ after ∧ raw ≠ [] ∧
      raw.length = (cellD mem cJsonArg).b.toNat ∧ ByteRange raw ∧
      (∀ k : Bytes, (cellD mem (cCall 4)).c = 1#64 →
        PathAt mem (cellD mem cJsonArg).a [.key k] →
        strictReading.value resp.body [.key k] raw) ∧
      (let ws := (raw.length :: (allWords raw).map BitVec.toNat).take (cellD mem (cT 1)).c.toNat
       cellD mem cWordsDg = wordsD H ws ∧ WordsIn H Q ws) := by
  obtain ⟨pos, acc, ret, header, init, fi, fo, scanner⟩ := jsonCalls_of_run hs run hr ok
  obtain ⟨resp, raw, l, t, found, good, body, ne, _, select, size, range, digest, asked⟩ :=
    agent_response_strict hs scanner rfl rfl (acc := acc) init rfl header rfl
  exact ⟨resp, raw, l, t, found, good, body, ne, size, range,
    select (entry_response_length hp hs run hr ok), digest, asked⟩

#assert_std_axioms entry_response_length entry_json_strict
#print axioms entry_response_length
#print axioms entry_json_strict
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
