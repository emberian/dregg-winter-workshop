-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonParsedField
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonLocated

/-! # The installed JSON extractor satisfies the bounded directory contract -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp Dg)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (strictReading)
open PanZk.Zkvm.SolanaSquared.PublicHttps (HasPublicHttps)
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json
open PanZk.WitnessedCall (Bytes readJson)
open PanZk.WitnessedCall.Text (streamBytes)

set_option autoImplicit false
set_option maxRecDepth 8192

variable {big : SemBook} {mem : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {r : SRec}

/-- The same call supplies the capture, the first field and the query
chain for the length and all nine words, including the partial last word. -/
theorem jsonExtractProg_at_path (hb : HasPublicHttps big cWebWords) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64) :
    jsonAtPathBoundedC strictReading H Q mem r.arg0 r.arg1 r.carry r.ret := by
  intro small base p key acc args bound path init ask
  have inputs : r.carry = initialCarry base p 1#64 1#64 10#64 66#64 acc := args
  obtain ⟨raw, l, t, eq, start, _, cap, close⟩ :=
    jsonExtractProg_receipt hb hs hd hr ok inputs bound path ⟨init, ask⟩
  obtain ⟨obj, v, hit, doc, whole, piece⟩ :=
    strictSelected hb hs (r := r) inputs bound small path.1 eq cap.1 start
  rw [← eq] at whole
  exact close obj v hit doc whole piece small base p key acc args bound path init ask

/-- Refusal is measured by the existing parser on the entire body.
This includes trailing input whenever the parser rejects it. -/
theorem jsonExtractProg_reject {cell : Nat} (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64)
    {base p count room len : Word} {acc : Dg} {key : Bytes}
    (args : r.carry = initialCarry base p 1#64 count room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat) (small : r.arg1.toNat < 2^32)
    (seg : SegAt mem p (.key key))
    (bad : readJson (streamBytes mem base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat)) = none) :
    r.status ≠ 0#64 := by
  intro ok
  obtain ⟨_, _, _, parsed⟩ := strictDocument hb hs hd hr ok args bound small seg
  cases bad.symm.trans parsed

#assert_std_axioms jsonExtractProg_at_path jsonExtractProg_reject
#print axioms jsonExtractProg_at_path
#print axioms jsonExtractProg_reject

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
