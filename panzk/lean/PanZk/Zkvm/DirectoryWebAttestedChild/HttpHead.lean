-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Readers
import PanZk.Zkvm.PublicHttpsHead
import PanZk.Zkvm.PublicHttpsHeadRun
import PanZk.Zkvm.PublicHttpsSound

/-! # Region 27 at the two public HTTPS call sites

Both callers pass the unchanged stream length, starting position zero and
six zeroes after the stream base. Region 28 receives the head's return as
its starting position. The head conclusion is independent of the choice
of JSON value relation. -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (Reading strictReading)
open PanZk.Zkvm.SolanaSquared.PublicHttps (HasPublicHttps)
open PanZk.Zkvm.SolanaSquared.PublicHttps.Head (runC book_run runC_parsed)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook (ridHttpHead httpHeadProg)
open PanZk.WitnessedCall (Bytes PathSeg)

set_option autoImplicit false
set_option maxRecDepth 8192

variable {big : SemBook} {cell : Nat} {sp : SpongeRel} {mem : Heap} {r : SRec}

/-- Use the full carry contract in `PublicHttps.ReaderProofs.http`.
The entry-only contract alone would give no induction hypothesis at a
nonzero byte position. -/
theorem httpHead_reader {H : Book.Comp} {Q : Book.Asked} {entry : RegionContract}
    {readers : Nat → RegionContract} (h : readers 27 = runC) :
    RegionSatisfiesContract big sp (PublicHttps.contracts big H Q entry readers)
      (SemDsl.SemM.regionC ridHttpHead "agent_fulfil_http_head" 1 7 httpHeadProg) :=
  PublicHttps.Head.run_satisfies (big := big) (sp := sp) (K := PublicHttps.contracts big H Q entry readers) h

/-- The installed head establishes the strict reading for any value reader. -/
theorem httpHead_with_value (value : Bytes → List PathSeg → Bytes → Prop)
    (hb : HasPublicHttps big cell) (hd : BookSem big mem sp r) (hr : r.region = 27#64)
    (ok : r.status = 0#64) :
    httpHeadC { strictReading with value } mem r.arg0 r.arg1 r.carry r.ret := by
  intro start zero
  obtain ⟨bound, resp, parsed, status, body, _⟩ :=
    runC_parsed (book_run hb hd hr ok) start (zero 1 (by decide) (by decide))
      (zero 5 (by decide) (by decide))
  exact ⟨bound, resp, parsed, status, body⟩

theorem httpHeadProg_correct (hb : HasPublicHttps big cell)
    (hd : BookSem big mem sp r) (hr : r.region = 27#64) (ok : r.status = 0#64) :
    httpHeadC strictReading mem r.arg0 r.arg1 r.carry r.ret :=
  httpHead_with_value strictReading.value hb hd hr ok

#assert_std_axioms httpHead_reader httpHead_with_value httpHeadProg_correct

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
