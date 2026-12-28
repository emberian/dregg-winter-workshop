-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilQuorum
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonAgentPath

/-! # The one-key path commitment checked by the agent entry -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.Book (cellD cellM_bwp)
open PanZk.Zkvm.SolanaSquared.DirectoryWebChild (AgentField checkPath_key_bwp)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option Elab.async false

variable {sp : SpongeRel} {H : Comp} {Q : Asked}

def singleFieldC (H : Comp) (Q : Asked) : RegionContract := fun m _ _ _ _ =>
  let p := (cellD m cJsonArg).a
  (cellD m (cCall 4)).c = 1#64 → (m p).1 = 1#64 →
    AgentField H Q m p (cellD m (cCall 5))

local macro "passKeyOp" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))

theorem singleField_region (hs : IsComp H Q sp) (K : BookContracts book)
    (he : K ridEntry = singleFieldC H Q) : RegionSatisfiesContract book sp K entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro m a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [he]
  clear hvc hcs
  unfold entryProg
  simp only [show cellM = Sovereign.Book.cellM from rfl, lit]
  mstep zero hzero
  iterate 44 passKeyOp -- terms and states
  iterate 14 passKeyOp -- deletion
  iterate 29 passKeyOp -- payout and transaction
  iterate 4 passKeyOp -- header, seat keys, server, template
  refine (cellM_bwp _).step ?_
  intro metadata _ _ _ ⟨_, bm, hm⟩
  have mc := bm.c
  refine (cellM_bwp _).step ?_
  intro root _ _ _ ⟨_, br, hr⟩
  iterate 9 passKeyOp -- header constraints and public request digest
  refine (cellM_bwp _).step ?_
  intro json _ _ _ ⟨_, bj, hj⟩
  have ja := bj.a
  refine (checkPath_key_bwp hs (by widx) (by widx) (by widx) hzero).step ?_
  intro digest _ _ _ ⟨bd, selected⟩
  refine (sameD_bwp bd (by dlt)).step ?_
  intro _ _ _ _ ⟨_, eq⟩
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
  dsimp only [singleFieldC]
  rw [← hm rfl, ← hj rfl, ← hr rfl, ← eq rfl]
  exact selected

theorem singleField_of_run (hs : IsComp H Q sp) {mem : Heap} {r : SRec}
    (run : BookSem book mem sp r) (hr : r.region = 0#64) (ok : r.status = 0#64) :
    singleFieldC H Q mem r.arg0 r.arg1 r.carry r.ret :=
  entry_calls_of_run (singleFieldC H Q) (singleField_region hs _ rfl) run hr ok

#assert_std_axioms singleField_region singleField_of_run
#print axioms singleField_region
#print axioms singleField_of_run
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
