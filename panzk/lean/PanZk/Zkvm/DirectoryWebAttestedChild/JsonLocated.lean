-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonBounded
import PanZk.Zkvm.PublicHttpsJsonTrace

/-! # The field still to identify in the directory's JSON scan

The actual entry pins the segment before the scanner is called. The
scanner yields a nonempty interval at a reachable token and the complete
chain of queries. The last clause below isolates the parser obligation
for that same interval. It uses the existing lexer and first-key lookup.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp Dg w64 recAt)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (strictReading)
open PanZk.Zkvm.SolanaSquared.PublicHttps (HasPublicHttps)
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json
open PanZk.WitnessedCall (Bytes JObj JVal PathSeg jsonLex ser)
open PanZk.WitnessedCall.Text (streamBytes)

set_option autoImplicit false
set_option maxRecDepth 8192

variable {big : SemBook} {mem : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked}
  {r : SRec} {base p : Word} {key : Bytes} {acc : Dg}

/-- Once the captured bytes have been identified in the parsed object,
the universal quantification over possible caller paths introduces no
additional choice. -/
theorem at_path_of_field
    (args : r.carry = initialCarry base p 1#64 1#64 10#64 66#64 acc)
    (path : PathAt mem p [.key key])
    {raw : Bytes} (cap : Captured H Q 66#64 10#64 (recAt mem (w64 cWebWords)) raw)
    {obj : JObj} {v : JVal} (hit : FirstField key v obj) (doc : obj.NumsOk)
    (whole : jsonLex (streamBytes mem base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat)) =
      some (ser (.obj obj))) (piece : jsonLex raw = some (ser v)) :
    jsonAtPathC strictReading H Q mem r.arg0 r.arg1 r.carry r.ret := by
  intro b q k a cs _ pin _ _
  have eq := args.symm.trans cs
  have eb : base = b := congrArg (fun xs : List Word => xs.getD 0 0#64) eq
  have ep : p = q := congrArg (fun xs : List Word => xs.getD 5 0#64) eq
  subst b q
  have ek := PathAt.unique pin path rfl
  obtain ⟨size, range, digest, asked⟩ := cap
  rw [ek]
  exact ⟨raw, size, range, hit.strict doc whole piece, digest, asked⟩

/-- The actual region 28 record from `WebEntryFacts.scan`, with the
residual obligation expressed in the vocabulary of WitnessedCall.Json.
No parse or successful path lookup is a premise of this theorem. -/
theorem jsonExtractProg_receipt (hb : HasPublicHttps big cWebWords) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (args : r.carry = initialCarry base p 1#64 1#64 10#64 66#64 acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat) (path : PathAt mem p [.key key])
    (init : acc = H Dg.zero ⟨66#64, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨66#64, 0#64, 0#64, 0#64⟩) :
    let body := streamBytes mem base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat)
    ∃ raw before after : Bytes,
      body = before ++ raw ++ after ∧
      StartWitness (AtToken mem (OnRun big mem sp r))
        (r.arg1, base, p, 1#64, 10#64, 66#64) (r.arg0.toNat + before.length) ∧
      (∀ segs : List PathSeg, (PathAt mem p segs ∧ segs.length = 1) ↔ segs = [.key key]) ∧
      Captured H Q 66#64 10#64 (recAt mem (w64 cWebWords)) raw ∧
      (∀ (obj : JObj) (v : JVal), FirstField key v obj → obj.NumsOk →
        jsonLex body = some (ser (.obj obj)) → jsonLex raw = some (ser v) →
        jsonAtPathBoundedC strictReading H Q mem r.arg0 r.arg1 r.carry r.ret) := by
  obtain ⟨raw, l, t, eq, _, start, cap⟩ := traced_of_run hb hs hd hr ok args bound rfl init
  refine ⟨raw, l, t, eq, start, ?_, cap, ?_⟩
  · intro segs
    exact ⟨fun h => PathAt.unique h.1 path h.2, fun e => by rw [e]; exact ⟨path, rfl⟩⟩
  · intro obj v hit doc whole piece _
    exact at_path_of_field (r := r) args path cap hit doc whole piece

#assert_std_axioms at_path_of_field jsonExtractProg_receipt
#print axioms at_path_of_field
#print axioms jsonExtractProg_receipt

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
