-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonCapture

/-! # Region 28 from its entry to its first captured byte

The steps below are edges of the evaluator's call log. In particular a
caller can transport an invariant down to the capture even when an
array element or a delimiter is read twice at the same position.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp Dg recAt)
open PanZk.WitnessedCall (Bytes)
open PanZk.WitnessedCall.Text (streamBytes)

set_option autoImplicit false
set_option maxRecDepth 8192

variable {big : SemBook} {mem : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {cell : Nat}
  {r x : SRec}

/-- A finite prefix of successful recursive scanner calls. Each edge
records the actual run of the parent, including the complete list of
call records and evidence for all the calls in that list. -/
inductive FromEntry (big : SemBook) (mem : Heap) (sp : SpongeRel) (entry : SRec) :
    SRec → Prop where
  | here : FromEntry big mem sp entry entry
  | step {parent child : SRec} {calls : List SRec}
      (prefixRun : FromEntry big mem sp entry parent)
      (region : parent.region = 28#64) (status : parent.status = 0#64)
      (run : PanZk.Zkvm.SemVmRefine.Runs big mem sp parent calls)
      (children : ∀ c ∈ calls, BookSem big mem sp c) (edge : child ∈ calls)
      (nextRegion : child.region = 28#64) (nextStatus : child.status = 0#64) :
      FromEntry big mem sp entry child

/-- A predicate on the entry and subsequent records, used by
`StartWitness` to retain both halves of the derivation. -/
def OnRun (big : SemBook) (mem : Heap) (sp : SpongeRel) (entry x : SRec) : Prop :=
  BookSem big mem sp x ∧ FromEntry big mem sp entry x

theorem trace_induction (hb : HasPublicHttps big cell) (entry : SRec) :
    ScannerInduction cell mem sp (OnRun big mem sp entry) := by
  intro x h reg ok P step
  obtain ⟨hd, trace⟩ := h
  revert reg ok trace
  induction hd with
  | mk x calls run children ih =>
    intro reg ok trace
    refine of_lane (CallOk := fun c => c.region = 28#64 → c.status = 0#64 → P c)
      hb run ?_ reg ok _ (step x ⟨⟨x, calls, run, children⟩, trace⟩ reg ok)
    intro c edge cr cs
    exact ih c edge cr cs (.step trace reg ok run children edge cr cs)

/-- The interval is nonempty even when the output quota is zero. The
invocation where it starts is connected to the original scanner entry
by a chain of successful calls on this heap. -/
theorem traced_of_run (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    {base path segments count room len : Word} {acc : Dg}
    (args : r.carry = initialCarry base path segments count room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat)
    (hc : count = if room = 0#64 then 0#64 else 1#64)
    (ha : if room = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨len, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨len, 0#64, 0#64, 0#64⟩) :
    ∃ raw l t : Bytes,
      streamBytes mem base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat) = l ++ raw ++ t ∧
      raw ≠ [] ∧ StartWitness (AtToken mem (OnRun big mem sp r))
        (r.arg1, base, path, segments, room, len) (r.arg0.toNat + l.length) ∧
      Captured H Q len room (recAt mem (BitVec.ofNat 64 cell)) raw :=
  located_via (trace_induction hb r) hs (r := r) ⟨hd, .here⟩ hr ok args bound hc ha

#assert_std_axioms trace_induction traced_of_run
#print axioms traced_of_run

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
