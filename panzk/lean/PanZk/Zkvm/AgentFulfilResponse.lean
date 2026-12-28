-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilQuorum

/-! # The record tree and HTTP calls in the agent entry

The tree starts at the record pointer of the same advice used by region
19. Its sentinel and the length bounds are checked by the caller. Region
27 receives the stream address and length from that advice.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.Book

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option Elab.async false

open PanZk.Zkvm.FpPcsLink (shifted)
variable {sp : SpongeRel}

open PanZk.WitnessedCall.RecordBook (adviceWord)

def responseCalls (sp : SpongeRel) : RegionContract := fun mem _ _ _ _ =>
  let f := cellD mem cFulfil
  let w := adviceWord (shifted mem f.b) (cellD mem cJsonArg).c
  (1 ≤ f.c.toNat ∧ f.c.toNat < 2^16) ∧
    (∃ tr, ranAt sp 24#64 mem (f.b + w 14) f.c [0#64, 0#64, f.b + w 17, f.c, f.d] tr ∧
      (mem (mem (mem tr).2).1).1 = 0#64) ∧
    ∃ body, ranAt sp 27#64 mem 0#64 (w 16) [f.b + w 15, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] body

/-- Retain the monotone wire bound through an operation whose result
does not occur in the return value. The caller still needs a successful run. -/
local macro "passOp" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))

/-- Keep the four bounds together when opening all the blocks of the agent. -/
local macro "openBlock" o:ident b:ident h:ident : tactic => `(tactic| (
  refine (cellM_bwp _).step ?_
  intro $o _ _ _ ⟨_, $b, $h⟩
  replace $h := $h rfl))

theorem responseCalls_region (K : BookContracts book)
    (h : K ridEntry = responseCalls sp) (ht : K ridTree = ranAt sp 24#64)
    (hh : K ridHttpHead = ranAt sp 27#64) :
    RegionSatisfiesContract book sp K entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  clear hvc hcs
  unfold entryProg
  simp only [show cellM = Sovereign.Book.cellM from rfl, lit]
  mstep zero hzero
  mstep one hone
  iterate 43 passOp -- openings
  iterate 14 passOp -- deletion
  iterate 29 passOp -- payout and transaction
  iterate 15 passOp -- request
  openBlock json bj hj
  have jc := bj.c
  iterate 2 passOp -- path
  openBlock ful bful hful
  have bb := bful.b
  have bc := bful.c
  have bd := bful.d
  iterate 8 passOp -- bases and quorum call
  iterate 15 passOp -- signed fields
  mstep advice hadvice
  iterate 5 passOp -- server secret commitment
  iterate 2 passOp -- response decryption
  mstep limit hlimit
  mstep lo hlo
  mstep hi hhi
  refine (bwp_cellsW (by widx) 2 7 (Nat.le_refl _)).step ?_
  intro loc nL _ _ ⟨_, bloc, lloc, hloc⟩
  have bound (i : Nat) : (loc.getD i zero).id < nL := by
    rw [List.getD_eq_getElem?_getD]
    cases e : loc[i]? with
    | none => simp only [Option.getD_none]; omega
    | some u => exact bloc u (List.mem_of_getElem? e)
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  have b3 := bound 3
  mstep recPtr hrecPtr
  mstep stream hstream
  mstep adv hadv
  mstep kt hkt
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro tree _ _ _ ⟨_, _, treeCall, _⟩
  mstep pair hpair
  mstep rest hrest
  mstep last hlast
  mstep eq heq
  iterate 6 passOp -- read the root, compute and check the response commitment
  mstep kh hkh
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro body _ _ _ ⟨_, _, headCall, _⟩
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
  have t := called ht hkt (by decide) (treeCall rfl rfl)
  have b := called hh hkh (by decide) (headCall rfl rfl)
  have locVal (i : Nat) (hi : i < 4) : V (loc.getD i zero).id =
      adviceWord (shifted mem (V ful.b.id)) (V json.c.id) (14 + i) := by
    rw [← getD_vs (V := V) (i := i) loc zero (by omega), hloc i hi, hadvice]
    simp only [if_pos True.intro, adviceWord, wd, shifted, w64, BitVec.add_assoc, show 2 * 7 = 14 by rfl]
  simp only [List.map_cons, List.map_nil, hrecPtr, hstream, hadv, hzero,
    locVal 0 (by decide), locVal 1 (by decide), locVal 2 (by decide), locVal 3 (by decide)] at t b
  have endAt : (mem (mem (mem (V tree.id)).2).1).1 = 0#64 :=
    (congrArg (fun p => (mem (mem p).1).1) hpair.2).symm.trans
      ((congrArg (fun p => (mem p).1) hrest.1).symm.trans (hlast.1.symm.trans (heq.trans hzero)))
  dsimp only [responseCalls]
  rw [← hful, ← hj]
  rw [hone] at hlo
  rw [hlimit] at hhi
  exact ⟨⟨hlo, Nat.lt_succ_of_le hhi⟩, ⟨V tree.id, t, endAt⟩, V body.id, b⟩

theorem responseCalls_of_run {mem : Heap} {r : SRec} (run : BookSem book mem sp r)
    (hr : r.region = 0#64) (ok : r.status = 0#64) :
    responseCalls sp mem r.arg0 r.arg1 r.carry r.ret :=
  entry_calls_of_run (responseCalls sp) (responseCalls_region _ rfl rfl rfl) run hr ok

#assert_std_axioms responseCalls_region responseCalls_of_run
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
