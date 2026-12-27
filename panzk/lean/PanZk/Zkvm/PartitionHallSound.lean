-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PartitionHallBook
import PanZk.Zkvm.GeneralVenueSound

/-! Settlement boundary of the binary hall. The successful audit is
a subderivation over the same heap and public terms. Both commitments,
both gains and the place below are extracted from the entry region. -/

namespace PanZk.Zkvm.GeneralVenueBook.Hall

open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemDsl SemVmState SemVmRefine SemBookWP
open SolanaSquared.Book

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

def opening (m : Heap) (base : Nat) : List Dg :=
  [recAt m (w64 base),recAt m (w64 (base+2))]

def Settled (H : Comp) (Q : Asked) (m : Heap) (s : SpongeRel) (pre terms : Dg) (ret : Word) : Prop :=
  let old := recAt m (w64 14)
  let now := recAt m (w64 18)
  (∃ fuel value left, BookSem book m s ⟨1#64,0#64,0#64,fuel,value,left,0#64,terms.words⟩) ∧
  pre = chainFrom H terms (opening m 14) ∧ ChainIn H Q terms (opening m 14) ∧
  ChainIn H Q terms (opening m 18) ∧
  Paid m ret (chainFrom H terms (opening m 18)) now.b (now.c - old.c) 0#64

theorem audit_bwp {z : U} (hz : z.id < n) (size : 10 ≤ n) :
    SemBWP mem sponge (BookSem book mem sponge) V g true n es (next 1 z z (dwAt 6).wires)
      (fun r n' es' => n ≤ n' ∧ ∃ fuel, BookSem book mem sponge
        ⟨1#64,V z.id,V z.id,fuel,V r.id,es'.fuel,0#64,((dwAt 6).v V).words⟩) := by
  unfold next lit
  bstep one ho
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [dwAt,DW.wires,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_,_,call,_⟩
  have c := call rfl
  rw [ho] at c
  exact ⟨by omega,_,c⟩

theorem entry_bwp (hs : IsComp H Q sponge) (size : 10 ≤ n) :
    SemBWP mem sponge (BookSem book mem sponge) V g true n es entry
      (fun r _ _ => Settled H Q mem sponge ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold entry lit
  bstep z hz
  refine (audit_bwp (by wlt) (by omega)).step ?_
  intro check _ _ _ ⟨_,_,auditRun⟩
  rw [hz] at auditRun
  gread 14 old ho
  gread 18 now hn
  gread 16 oldList hl
  refine (chainM_bwp hs _ (by dlt) (by dall)).step ?_
  intro pre _ _ _ ⟨_,⟨_,_,_,_⟩,before⟩
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,eq⟩
  gread 20 nowList hm
  refine (chainM_bwp hs _ (by dlt) (by dall)).step ?_
  intro post _ _ _ ⟨_,⟨_,_,_,_⟩,after⟩
  bstep cash hc
  refine (finish_bwp (by dlt) (by wlt) (by wlt) (by wlt)).weaken ?_
  intro r _ _ _ paid
  obtain ⟨hpre, qpre⟩ := before rfl
  obtain ⟨hpost, qpost⟩ := after rfl
  rw [hpost,hc,hz] at paid
  unfold Settled opening
  change _ ∧ _ = chainFrom H _ [recAt mem (w64 14),recAt mem (w64 16)] ∧
    ChainIn H Q _ [recAt mem (w64 14),recAt mem (w64 16)] ∧
    ChainIn H Q _ [recAt mem (w64 18),recAt mem (w64 20)] ∧
    Paid mem _ (chainFrom H _ [recAt mem (w64 18),recAt mem (w64 20)]) _ _ _
  rw [← ho,← hn,← hl,← hm]
  exact ⟨⟨_,_,_,auditRun⟩,(eq rfl).trans hpre,qpre,qpost,paid⟩

/-- Use the actual derivations of the calls on this heap. The guard on a
call to the audit is the entry guard, so its result cannot be skipped. -/
theorem extract {prog : SemM U} {r : SRec} {rs : List Reply} {P : Word → Prop}
    (len : r.carry.length = 8)
    (wp : ∀ (v : Nat → Word) (e : ESt), (∀ i < 8, v (2+i) = r.carry.getD i 0#64) →
      SemBWP mem sponge (BookSem book mem sponge) v ⟨10⟩ true 11 e prog (fun x _ _ => P (v x.id)))
    (status : (evalSrc (SemM.regionC 0 "entry" 1 8 prog) r.arg0 r.arg1 r.fuelIn r.carry rs).status = 0#64)
    (log : ∀ qr ∈ (evalSrc (SemM.regionC 0 "entry" 1 8 prog) r.arg0 r.arg1 r.fuelIn r.carry rs).log,
      EnvLogOk mem sponge (BookSem book mem sponge) qr) :
    P (evalSrc (SemM.regionC 0 "entry" 1 8 prog) r.arg0 r.arg1 r.fuelIn r.carry rs).ret :=
  (SemM.evalSrcC_wp 0 "entry" 1 8 prog r.arg0 r.arg1 r.fuelIn r.carry len rs
    (fun value lg => (∀ qr ∈ lg, EnvLogOk mem sponge (BookSem book mem sponge) qr) → P value)
    (fun v e _ _ hv _ => ⟨fun hl hg hv' ag st lg => (wp v e hv).hold hl hg hv' ag st lg⟩)
    status).2 log

theorem entryId {src : SemSrc} (member : src ∈ book.srcs) (id : BitVec.ofNat 64 src.regionId = 0#64) :
    src = region 0 8 "entry" entry := by
  simp only [book,program,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact False.elim ((by decide : BitVec.ofNat 64 1 ≠ 0#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 2 ≠ 0#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 3 ≠ 0#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 4 ≠ 0#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 5 ≠ 0#64) id)

theorem sound (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (start : r.region = 0#64) (ok : r.status = 0#64) :
    Settled H Q mem sponge (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  cases run with
  | mk _ calls did children =>
    obtain ⟨src,member,id,len,rs,ret,_,status,logs,replies⟩ := did
    have atEntry := entryId member (id.trans start)
    subst src
    change r.carry.length = 8 at len
    unfold region at ret status logs replies
    rw [← SemM.regionC_eq_regionCF] at ret status logs replies
    rw [← ret]
    refine extract (mem := mem) (sponge := sponge) (r := r) (prog := entry) (P := Settled H Q mem sponge (dgAt r.carry 0) (dgAt r.carry 4))
      len ?_ (status.trans ok) ?_
    · intro v e hv
      obtain ⟨a,b⟩ := Bands.inputs hv
      rw [← a,← b]
      exact entry_bwp hs (by decide)
    · intro qr h
      refine ⟨replies qr h,fun c hc => children c ?_⟩
      rw [← logs]
      exact List.mem_filterMap.mpr ⟨qr,h,hc⟩

#assert_std_axioms audit_bwp entry_bwp sound

end PanZk.Zkvm.GeneralVenueBook.Hall
