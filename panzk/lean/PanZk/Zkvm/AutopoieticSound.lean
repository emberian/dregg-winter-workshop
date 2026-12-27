-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AutopoieticBook
import PanZk.Zkvm.GeneralVenueSound

/-! Settlement boundary of the two-asset venue. The successful audit is
a subderivation over the same heap and public terms. Both commitments,
both gains and the place below are extracted from the entry region. -/

namespace PanZk.Zkvm.GeneralVenueBook.Autopoietic

open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemDsl SemVmState SemVmRefine SemBookWP
open SolanaSquared.Book

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

def opening (m : Heap) (base cohorts total : Nat) : List Dg :=
  [recAt m (w64 base), recAt m (w64 (base+2)), recAt m (w64 (base+4)),
   recAt m (w64 (base+6)), recAt m (w64 (base+8)), recAt m (w64 38),
   recAt m (w64 cohorts), recAt m (w64 total)]

theorem commit_bwp (hs : IsComp H Q sponge) (base cohorts total : Nat)
    {t : DW} (ht : t.Lt n) :
    SemBWP mem sponge CallOk V g true n es (commit t base cohorts total)
      (fun r n' _ => n ≤ n' ∧ r.Lt n' ∧
        r.v V = chainFrom H (t.v V) (opening mem base cohorts total) ∧
        ChainIn H Q (t.v V) (opening mem base cohorts total)) := by
  unfold commit
  refine (atD_bwp base).step ?_
  intro a _ _ _ ⟨_,⟨_,_,_,_⟩,ha⟩
  refine (atD_bwp (base+2)).step ?_
  intro b _ _ _ ⟨_,⟨_,_,_,_⟩,hb⟩
  refine (atD_bwp (base+4)).step ?_
  intro c _ _ _ ⟨_,⟨_,_,_,_⟩,hc⟩
  refine (atD_bwp (base+6)).step ?_
  intro d _ _ _ ⟨_,⟨_,_,_,_⟩,hd⟩
  refine (atD_bwp (base+8)).step ?_
  intro e _ _ _ ⟨_,⟨_,_,_,_⟩,he⟩
  refine (atD_bwp 38).step ?_
  intro f _ _ _ ⟨_,⟨_,_,_,_⟩,hf⟩
  refine (atD_bwp cohorts).step ?_
  intro x _ _ _ ⟨_,⟨_,_,_,_⟩,hx⟩
  refine (atD_bwp total).step ?_
  intro y _ _ _ ⟨_,⟨_,_,_,_⟩,hy⟩
  refine (chainM_bwp hs _ (ht.mono (by omega)) (by dall)).weaken ?_
  intro r _ _ _ ⟨_,hr,h⟩
  refine ⟨by omega,hr,?_⟩
  unfold opening
  rw [← ha,← hb,← hc,← hd,← he,← hf,← hx,← hy]
  exact h rfl

def Settled (H : Comp) (Q : Asked) (m : Heap) (s : SpongeRel) (pre terms : Dg) (ret : Word) : Prop :=
  let before := opening m 18 40 60
  let after := opening m 28 42 62
  let old := recAt m (w64 60)
  let now := recAt m (w64 62)
  (∃ fuel value left, BookSem book m s ⟨1#64,0#64,0#64,fuel,value,left,0#64,terms.words⟩) ∧
  pre = chainFrom H terms before ∧ ChainIn H Q terms before ∧ ChainIn H Q terms after ∧
  Paid m ret (chainFrom H terms after) (recAt m (w64 36)).a (now.a - old.a) (now.b - old.b)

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
  dsimp only
  bstep z hz
  refine (audit_bwp (by wlt) (by omega)).step ?_
  intro check _ _ _ ⟨_,_,auditRun⟩
  rw [hz] at auditRun
  refine (commit_bwp hs 18 40 60 (by dlt)).step ?_
  intro pre _ _ _ ⟨_,⟨_,_,_,_⟩,hpre,qpre⟩
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,eq⟩
  refine (commit_bwp hs 28 42 62 (by dlt)).step ?_
  intro post _ _ _ ⟨_,⟨_,_,_,_⟩,hpost,qpost⟩
  gread 60 old hold
  gread 62 now hnow
  gread 36 depth hd
  bstep cash hc
  bstep tokens ht
  refine (finish_bwp (by dlt) (by wlt) (by wlt) (by wlt)).weaken ?_
  intro r _ _ _ paid
  rw [hpost,hc,ht] at paid
  unfold Settled
  rw [← hold,← hnow,← hd]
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
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact False.elim ((by decide : BitVec.ofNat 64 1 ≠ 0#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 2 ≠ 0#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 3 ≠ 0#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 4 ≠ 0#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 5 ≠ 0#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 6 ≠ 0#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 7 ≠ 0#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 8 ≠ 0#64) id)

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

#assert_std_axioms commit_bwp entry_bwp sound

end PanZk.Zkvm.GeneralVenueBook.Autopoietic
