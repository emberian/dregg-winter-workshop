-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonAgentEntry
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonAgentInput

/-! # The agent's checked path cells, strict JSON selection and letter words -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.Book (cellD WordsIn)
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json (allWords)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (strictReading)
open PanZk.Zkvm.SolanaSquared.DirectoryWebChild (AgentField)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.WitnessedCall.RecordBook (adviceWord)
open PanZk.WitnessedCall.Text (streamBytes)
open PanZk.WitnessedCall (Bytes ByteRange readResponse)

set_option autoImplicit false
set_option maxRecDepth 8192

variable {sp : SpongeRel} {H : Comp} {Q : Asked} {mem : Heap} {r : SRec}

/-- When the checked metadata selects one key, its length, bytes,
padding and path digest follow from the entry. The same key selects
the first field whose raw text produced the quota-limited letter. -/
theorem entry_pinned_field (hp : MlDsaBook.IsPerm sp) (hs : IsComp H Q sp)
    (run : BookSem book mem sp r) (hr : r.region = 0#64) (ok : r.status = 0#64)
    (one : (cellD mem (cCall 4)).c = 1#64) (tag : (mem (cellD mem cJsonArg).a).1 = 1#64) :
    let p := (cellD mem cJsonArg).a
    let k := streamBytes mem (p + 1#64) 0 (mem p).2.toNat
    let f := cellD mem cFulfil
    let w := adviceWord (shifted mem f.b) (cellD mem cJsonArg).c
    AgentField H Q mem p (cellD mem (cCall 5)) ∧
    ∃ resp, ∃ raw before after : Bytes,
      readResponse (streamBytes mem (f.b + w 15) 0 (w 16).toNat) = some resp ∧
      resp.status = 200 ∧ resp.body = before ++ raw ++ after ∧ raw ≠ [] ∧
      raw.length = (cellD mem cJsonArg).b.toNat ∧ ByteRange raw ∧
      strictReading.value resp.body [.key k] raw ∧
      (let ws := (raw.length :: (allWords raw).map BitVec.toNat).take (cellD mem (cT 1)).c.toNat
       cellD mem cWordsDg = wordsD H ws ∧ WordsIn H Q ws) := by
  have field := singleField_of_run hs run hr ok one tag
  obtain ⟨resp, raw, l, t, found, good, body, ne, size, range, select, out⟩ :=
    entry_json_strict hp hs run hr ok
  exact ⟨field, resp, raw, l, t, found, good, body, ne, size, range, select _ one field.1, out⟩

#assert_std_axioms entry_pinned_field
#print axioms entry_pinned_field
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
