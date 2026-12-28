-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilBookFacts
import PanZk.Zkvm.AgentFulfilBookBound
import PanZk.Zkvm.PublicHttpsResponse

/-! # The quorum and response calls made by a successful fulfilment

The quorum arguments are the seat count and threshold in the request. The carry
selects the even base of the quorum data. The proof keeps the actual
return values. Region 19 opens a response stream. Binding its records
to the signed commitment still requires the tree reader.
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

def ranAt (sp : SpongeRel) (i : Word) : RegionContract := fun mem n t cs ret =>
  ∃ f f', BookSem book mem sp ⟨i, n, t, f, ret, f', 0#64, cs⟩

def verifierCalls (sp : SpongeRel) : RegionContract := fun mem _ _ _ _ =>
  let base := (cellD mem cFulfil).a
  base.getLsbD 0 = false ∧
    (∃ ret, ranAt sp 1#64 mem (cellD mem (cCall 0)).c (cellD mem (cCall 0)).d [base] ret) ∧
    (cellD mem cFulfil).b.getLsbD 0 = false ∧
    ∃ ret, ranAt sp 19#64 mem (cellD mem cJsonArg).c 0#64 [(cellD mem cFulfil).b] ret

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

theorem verifierCalls_region (K : BookContracts book)
    (h : K ridEntry = verifierCalls sp) (hq : K ridQuorum = ranAt sp 1#64)
    (hrec : K ridRecord = ranAt sp 19#64) :
    RegionSatisfiesContract book sp K entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  clear hvc hcs
  unfold entryProg
  simp only [show cellM = Sovereign.Book.cellM from rfl, lit]
  mstep zero hzero
  iterate 44 passOp -- opening
  iterate 14 passOp -- deletion
  iterate 29 passOp -- payout and transaction
  openBlock first bfirst hfirst
  iterate 14 passOp -- other request blocks
  openBlock json bj hj
  have jc := bj.c
  iterate 2 passOp -- path
  openBlock ful bful hful
  have ba := bful.a
  have bc := bfirst.c
  have bd := bfirst.d
  mstep bit hbit
  refine (SemBWP.of_semWP (wp_trapWhenW (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, clearBit⟩
  passOp
  have bb := bful.b
  mstep rb hrb
  refine (SemBWP.of_semWP (wp_trapWhenW (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, recordBit⟩
  passOp
  mstep kq hkq
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro result _ _ _ ⟨_, _, subcall, _⟩
  iterate 15 passOp -- signed fields
  iterate 6 passOp -- server secret commitment
  mstep kr hkr
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro rr _ _ _ ⟨_, _, recordCall, _⟩
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
  have evenR := recordBit rfl
  rw [hrb, maskOf_getLsbD_zero] at evenR
  have recResult := called hrec hkr (by decide) (recordCall rfl rfl)
  have even := clearBit rfl
  rw [hbit, maskOf_getLsbD_zero] at even
  have q := called hq hkq (by decide) (subcall rfl rfl)
  unfold verifierCalls
  rw [← hful, ← hfirst, ← hj, ← hzero]
  exact ⟨even, ⟨V result.id, q⟩, evenR, V rr.id, recResult⟩

/-- For each non-entry call, retain its whole successful execution so
that the appropriate installed reader can be applied independently. -/
theorem entry_calls_of_run (E : RegionContract)
    (vc : RegionSatisfiesContract book sp
      (fun i => if i = 0 then E else ranAt sp (BitVec.ofNat 64 i)) entrySrc)
    {mem : Heap} {r : SRec} (run : BookSem book mem sp r)
    (hr : r.region = 0#64) (ok : r.status = 0#64) :
    E mem r.arg0 r.arg1 r.carry r.ret := by
  let K : BookContracts book := fun i =>
    if i = 0 then E else ranAt sp (BitVec.ofNat 64 i)
  change RegionSatisfiesContract book sp K entrySrc at vc
  induction run with
  | mk r calls runs children ih =>
    obtain ⟨src, hm, hi, hc, rs, ret, _, st, hf, env⟩ := runs
    have he : entrySrc ∈ book.srcs :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))
    have eq := uniqueRegionIds_eq_of_bv agentFulfil_unique src hm entrySrc he
      (by rw [hi, hr, entrySrc, PublicHttps.regionC_id]; rfl)
    subst src
    change K ridEntry mem r.arg0 r.arg1 r.carry r.ret
    rw [← ret, ← show entrySrc.regionId = ridEntry from program_id ..]
    refine vc mem r.arg0 r.arg1 r.fuelIn r.carry rs hc (st.trans ok) ?_
    intro qr hqr
    refine ⟨env _ hqr, fun c hcr success => ?_⟩
    have cm : c ∈ calls := by
      rw [← hf]
      exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩
    by_cases hz : c.region.toNat = 0
    · rw [hz]
      exact ih c cm (BitVec.eq_of_toNat_eq hz) success
    have child : BookSem book mem sp c := children c cm
    obtain ⟨reg, a, b, fi, ret', fo, status, cs⟩ := c
    change status = 0#64 at success
    subst status
    change K reg.toNat mem a b cs ret'
    change reg.toNat ≠ 0 at hz
    simp only [K, ite_eq_right hz, BitVec.ofNat_toNat]
    exact ⟨fi, fo, child⟩

theorem verifierCalls_of_run {mem : Heap} {r : SRec} (run : BookSem book mem sp r)
    (hr : r.region = 0#64) (ok : r.status = 0#64) :
    verifierCalls sp mem r.arg0 r.arg1 r.carry r.ret :=
  entry_calls_of_run (verifierCalls sp) (verifierCalls_region _ rfl rfl rfl) run hr ok

theorem quorum_contract_of_run {inner : RegionContract}
    (hb : PublicHttps.HasPublicHttps book cWordsDg) (pq : PublicHttps.QuorumProofs sp inner)
    {mem : Heap} {r : SRec} (run : BookSem book mem sp r)
    (hr : r.region = 0#64) (ok : r.status = 0#64) :
    ∃ ret, inner (shifted mem (cellD mem cFulfil).a) (cellD mem (cCall 0)).c
      (cellD mem (cCall 0)).d [] ret := by
  obtain ⟨even, ⟨ret, f, f', subrun⟩, _, _⟩ := verifierCalls_of_run run hr ok
  exact ⟨ret, PublicHttps.quorumAt_sound hb pq subrun rfl rfl even⟩

open PanZk.WitnessedCall (leWords appStream realPrimitives)
open PanZk.WitnessedCall.Text (streamBytes)
open PanZk.WitnessedCall.RecordBook (Secret32 adviceWord RecordsAt)

/-- No assumption about a signed layout is needed to establish decryption
of the response in the heap of the entry. -/
theorem response_of_run {H : Comp} {Q : Asked} (hs : IsComp H Q sp)
    (hb : PublicHttps.HasPublicHttps book cWordsDg)
    {mem : Heap} {r : SRec} (run : BookSem book mem sp r)
    (hr : r.region = 0#64) (ok : r.status = 0#64) :
    let base := (cellD mem cFulfil).b
    let w := adviceWord (shifted mem base) (cellD mem cJsonArg).c
    ∃ s opened, Secret32 s ∧ (List.range 4).map w = leWords 4 s ∧
      RecordsAt mem (base + w 14) opened ∧
      appStream realPrimitives true s 0 opened =
        some (streamBytes mem (base + w 15) 0 (w 16).toNat) := by
  obtain ⟨_, _, even, ret, f, f', subrun⟩ := verifierCalls_of_run run hr ok
  have recOK := PublicHttps.recordAt_sound hb hs subrun rfl rfl
  obtain ⟨s, h32, hw, ⟨_, opened, ho, _, ha⟩, _⟩ := recOK even
  dsimp only [List.getD_cons_zero] at ha
  rw [PublicHttps.shifted_streamBytes, Nat.sub_zero, show (!(0#64).getLsbD 0) = true by decide] at ha
  exact ⟨s, opened, h32, hw, PublicHttps.shifted_recordsAt ho, ha⟩

#assert_std_axioms entry_calls_of_run verifierCalls_region verifierCalls_of_run quorum_contract_of_run response_of_run
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
