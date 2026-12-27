-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PartitionHallBook
import PanZk.Zkvm.GeneralVenueSound
import PanZk.Zkvm.PartitionRightsSound
import PanZk.Zkvm.AutopoieticCrossing

/-! Settlement boundary of the binary hall. Clearing is conditional on action 2. The successful audit is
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


/-- At dispatch a clearing leaves the number of orders and the entire
cash reserve unchanged. The posted pair of prices adds to the lot
value as a natural number, and only an open batch can clear. -/
def Clearing (m : Heap) : Prop :=
  let t := recAt m (w64 8)
  let cfg := recAt m (w64 12)
  let old := recAt m (w64 14)
  let now := recAt m (w64 18)
  let a := recAt m (w64 22)
  let slot := (recAt m (w64 2)).b
  a.a = w64 2 →
    old.a = w64 0 ∧ 0 < old.b.toNat ∧ old.b = now.b ∧ old.c = now.c ∧
    t.c.toNat ≤ slot.toNat ∧ slot.toNat < t.d.toNat ∧
    a.c.toNat + a.d.toNat = t.b.toNat * cfg.a.toNat

local macro "hallD" : tactic => `(tactic| exact ⟨by vlt,by vlt,by vlt,by vlt⟩)
local macro "hallDs" : tactic => `(tactic| repeat first
  | exact fun _ h => absurd h List.not_mem_nil
  | refine List.forall_mem_cons.2 ⟨by hallD, ?_⟩)

def StartsScan (m : Heap) (s : SpongeRel) : Prop :=
  (w64 2).toNat ≤ (recAt m (w64 22)).a.toNat →
    ∃ u, BookSem book m s u ∧ u.region = 3#64 ∧ u.status = 0#64 ∧ u.arg0.toNat = 0 ∧ u.arg1 = w64 38

set_option maxHeartbeats 5500000 in
theorem dispatch_clearing_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge (BookSem book mem sponge) V g true 7 es dispatch (fun _ _ _ => Clearing mem ∧ StartsScan mem sponge) := by
  unfold dispatch lit
  bstep z hz
  bstep one h1
  gread 8 t ht
  gread 12 cfg hc
  gread 14 old ho
  gread 18 now hnow
  gread 22 a ha
  gread 2 p hp
  bstep tag htag
  bstep _check checked
  bstep _q hq
  bstep _window window
  bstep _lot hlot
  bstep _cap cap
  bstep limit hlimit
  gle bound
  bfrag Autopoietic.checkedProduct (by vlt) (by vlt) with whole total
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_,_⟩
  gread 10 issuer hi
  refine (chainM_bwp hs _ (by hallD) (by hallDs)).step ?_
  intro digest _ _ _ ⟨_,⟨_,_,_,_⟩,_⟩
  refine (sameD_bwp (by hallD) (by hallD)).step ?_
  intro _ _ _ _ _
  gle flag
  bstep _old hd
  bstep _now hd'
  gle count
  gle count'
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_,_⟩
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_,_⟩
  bstep three h3
  gle action
  bstep two h2
  bstep adding hdo
  bstep two' h2'
  bstep clear hclear
  bstep three' h3'
  bstep take htake
  refine Partition.bwp_skip.step ?_
  intro _ _ _ _ _
  refine (Partition.bwp_withGuard_unit (P := Clearing mem) (by vlt) ?_).step ?_
  · intro _ _ _ _ _ _
    bstep _some pos
    bstep _open opened
    gle lower
    bstep _hi upper
    bstep _same same
    bstep _cash cash
    bfrag Ladder.plus_bwp (by vlt) (by vlt) with cents sum
    bfrag Autopoietic.checkedProduct (by vlt) (by vlt) with value unit
    refine (SemBWP.of_semWP (wp_requireEqW (by vlt) (by vlt))).weaken ?_
    intro _ _ _ _ ⟨_,_,eq⟩
    have eq := eq rfl
    refine ⟨by omega, ?_⟩
    dsimp only [Clearing]
    rw [← ht,← hc,← ho,← hnow,← ha,← hp]
    intro _
    rw [hz] at pos opened
    exact ⟨opened,pos,same,cash,lower,upper,by dsimp only [DW.v]; rw [← sum,← unit,eq]⟩
  intro _ _ _ _ ⟨_,cleared⟩
  refine Partition.bwp_skip.step ?_
  intro _ _ _ _ _
  bstep after ha'
  bstep _sameFlag flag'
  bstep two'' htwo
  bstep three'1 hthree
  bstep go hgo
  bstep data_ hdata
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro w h
    simp only [DW.wires,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro _ _ _ _ ⟨_,_,call,_⟩
  constructor
  · intro clear_
    have x : V a.a.id = w64 2 := by rw [← ha] at clear_; exact clear_
    exact cleared (by rw [hclear, h2', maskOf_getLsbD_zero, x]; simp) clear_
  · intro run_
    rw [← ha] at run_
    have next_ := call rfl
    have no : ¬(V adding.id).getLsbD 0 = true := by
      rw [hdo,maskOf_getLsbD_zero,decide_eq_true_eq,h2]
      exact Nat.not_lt_of_ge run_
    rw [hgo,ite_eq_right no,hthree,hz,hdata] at next_
    exact ⟨_,next_,rfl,rfl,rfl,rfl⟩

theorem dispatch_clearing (hs : IsComp H Q sponge) {u : SRec} (run : BookSem book mem sponge u)
    (start : u.region = 1#64) (ok : u.status = 0#64) : Clearing mem ∧ StartsScan mem sponge := by
  cases run with
  | mk _ calls did children =>
    obtain ⟨src,member,id,len,rs,_,_,status,logs,replies⟩ := did
    have first : src = region 1 4 "dispatch" dispatch := by
      have at_ := id.trans start
      simp only [book,program,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim ((by decide : BitVec.ofNat 64 0 ≠ 1#64) at_)
      · rfl
      · exact False.elim ((by decide : BitVec.ofNat 64 2 ≠ 1#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 3 ≠ 1#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 4 ≠ 1#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 5 ≠ 1#64) at_)
    subst src
    change u.carry.length = 4 at len
    unfold region at status logs replies
    rw [← SemM.regionC_eq_regionCF] at status logs replies
    refine (SemM.evalSrcC_wp 1 "dispatch" 1 4 dispatch u.arg0 u.arg1 u.fuelIn u.carry len rs
      (fun _ lg => (∀ qr ∈ lg, EnvLogOk mem sponge (BookSem book mem sponge) qr) → Clearing mem ∧ StartsScan mem sponge)
      (fun v e _ _ _ _ => ⟨fun hl hg hv ag st lg =>
        (dispatch_clearing_bwp (mem := mem) (V := v) (g := ⟨6⟩) (es := e) hs).hold hl hg hv ag st lg⟩)
      (status.trans ok)).2 ?_
    intro qr h
    refine ⟨replies qr h,fun c hc => children c ?_⟩
    rw [← logs]
    exact List.mem_filterMap.mpr ⟨qr,h,hc⟩

theorem clearing_of_run (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (start : r.region = 0#64) (ok : r.status = 0#64) : Clearing mem := by
  obtain ⟨_,_,_,a⟩ := (sound hs run start ok).1
  exact (dispatch_clearing hs a rfl rfl).1

#assert_std_axioms dispatch_clearing_bwp dispatch_clearing clearing_of_run


/-- Demand for one row. For an offer the quantity is what the owner
keeps. For a bid it is what the owner buys. -/
def RowDemand (o a : Dg) (x : Word) : Prop :=
  let price := (if o.b = w64 2 then 0 else a.c.toNat) +
               (if o.b = w64 1 then 0 else a.d.toNat)
  x.toNat ≤ o.c.toNat ∧ (o.d.toNat ≤ price ∨ x = o.c) ∧ (price ≤ o.d.toNat ∨ x = w64 0)

def ScannedOrder (m : Heap) (i ptr : Word) : Prop :=
  let a := recAt m (w64 22)
  let o := recAt m (ptr + 2#64)
  let c := recAt m (ptr + 4#64)
  (a.a = w64 2 → RowDemand o a (recAt m (ptr + 6#64)).a) ∧
  (a.a = w64 3 → i = a.b →
    recAt m ptr = recAt m (w64 24) ∧ o = recAt m (w64 26) ∧ c = recAt m (w64 28) ∧
    (recAt m (w64 14)).c.toNat = (recAt m (w64 18)).c.toNat + c.a.toNat)

theorem hallSub {x y : U} (hx : x.id < n) (hy : y.id < n) :
    SemBWP mem sponge CallOk V g true n es (sub x y) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧ (V o.id).toNat + (V y.id).toNat = (V x.id).toNat) := by
  unfold sub
  gle enough
  refine (SemBWP.of_semWP (wp_subW (by vlt) (by vlt))).weaken ?_
  intro _ _ _ _ ⟨_,id_,_,eq⟩
  refine ⟨by omega,id_,?_⟩
  rw [eq,BitVec.toNat_sub]
  have := (V x.id).isLt
  omega

def NextRow (m : Heap) (s : SpongeRel) (i ptr : Word) : Prop :=
  i.toNat + 1 < (recAt m (w64 14)).b.toNat →
    ∃ u, BookSem book m s u ∧ u.region = 3#64 ∧ u.status = 0#64 ∧
      u.arg0.toNat = i.toNat + 1 ∧ u.arg1 = ptr + 8#64

set_option maxHeartbeats 5500000 in
theorem scan_order_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge (BookSem book mem sponge) V g true 17 es scan
      (fun _ _ _ => NextRow mem sponge (V 0) (V 1) ∧ ScannedOrder mem (V 0) (V 1)) := by
  unfold scan lit
  dsimp only
  bstep z hz
  refine (readD_bwp (by vlt)).step ?_
  intro who _ _ _ ⟨_,⟨_,_,_,_⟩,hw⟩
  have hw := hw rfl
  bstep p2 h2
  refine (readD_bwp (by vlt)).step ?_
  intro o _ _ _ ⟨_,⟨_,_,_,_⟩,ho⟩
  have ho := ho rfl
  bstep p4 h4
  refine (readD_bwp (by vlt)).step ?_
  intro c _ _ _ ⟨_,⟨_,_,_,_⟩,hc⟩
  have hc := hc rfl
  gread 22 a ha
  refine (chainM_bwp hs _ (by hallD) (by hallDs)).step ?_
  intro old _ _ _ ⟨_,⟨_,_,_,_⟩,_⟩
  bstep two ht
  bstep clear hclear
  bstep notClear hn
  bstep equal he
  bstep drop hd
  refine (Partition.bwp_withGuard_unit (P :=
      who.v V = recAt mem (w64 24) ∧ o.v V = recAt mem (w64 26) ∧ c.v V = recAt mem (w64 28) ∧
      (recAt mem (w64 14)).c.toNat = (recAt mem (w64 18)).c.toNat + (V c.a.id).toNat) (by vlt) ?_).step ?_
  · intro _ _ _ _ _ _
    gread 24 dst dst_
    refine (sameD_bwp (by hallD) (by hallD)).step ?_
    intro _ _ _ _ ⟨_,person⟩
    gread 26 order order_
    refine (sameD_bwp (by hallD) (by hallD)).step ?_
    intro _ _ _ _ ⟨_,orderEq⟩
    gread 28 paid paid_
    refine (sameD_bwp (by hallD) (by hallD)).step ?_
    intro _ _ _ _ ⟨_,paidEq⟩
    gread 14 before hb
    gread 18 after ha'
    bfrag Ladder.plus_bwp (by vlt) (by vlt) with total sum
    refine (SemBWP.of_semWP (wp_requireEqW (by vlt) (by vlt))).weaken ?_
    intro _ _ _ _ ⟨_,_,cash⟩
    refine ⟨by omega, (person rfl).trans dst_, (orderEq rfl).trans order_, (paidEq rfl).trans paid_, ?_⟩
    rw [← hb,← ha']
    dsimp only [DW.v]
    rw [cash rfl,sum]
  intro _ _ _ _ ⟨_,dropped⟩
  bstep two' ht'
  bstep e₂ he₂
  bstep left hl
  bstep one h1
  bstep e₁ he₁
  bstep right hr
  bstep x hx
  bstep y hy
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with price hp
  bstep p6 h6
  refine (readD_bwp (by vlt)).step ?_
  intro choice _ _ _ ⟨_,⟨_,_,_,_⟩,hf⟩
  have hf := hf rfl
  bstep fill hFill
  gle lots
  refine (Partition.bwp_withGuard_unit (P :=
      ((V o.d.id).toNat ≤ (V price.id).toNat ∨ V fill.id = V o.c.id) ∧
      ((V price.id).toNat ≤ (V o.d.id).toNat ∨ V fill.id = V z.id)) (by vlt) ?_).step ?_
  · intro _ _ _ _ _ _
    refine (SemBWP.of_semWP (wp_leW (by vlt) (by vlt))).step ?_
    intro lo _ _ _ ⟨_,_,_,lo_⟩
    bstep all hall
    bstep ok₁ hok₁
    bstep _check₁ hcheck₁
    refine (SemBWP.of_semWP (wp_leW (by vlt) (by vlt))).step ?_
    intro hi _ _ _ ⟨_,_,_,hi_⟩
    bstep none hnone
    bstep ok₂ hok₂
    refine (SemBWP.of_semWP (wp_requireW (by vlt))).weaken ?_
    intro _ _ _ _ ⟨_,_,hcheck₂⟩
    refine ⟨by omega, ?_, ?_⟩
    · simpa [hok₁,lo_,hall,BitVec.getLsbD_or] using hcheck₁
    · simpa [hok₂,hi_,hnone,BitVec.getLsbD_or] using hcheck₂ rfl
  intro _ _ _ _ ⟨_,demand⟩
  bstep sell hsell
  bstep unsold hu
  bstep traded htraded
  bstep unitPrice hprice
  bfrag Autopoietic.checkedProduct (by vlt) (by vlt) with value hval
  bstep charge hcharge
  refine (hallSub (by vlt) (by vlt)).step ?_
  intro refund _ _ _ ⟨_,_,hrefund⟩
  bstep receive hreceive
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with cash hcash
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_,_⟩
  gread 12 cfg hcfg
  bfrag Autopoietic.checkedProduct (by vlt) (by vlt) with units hunits
  bstep ownedX hownX
  bstep ownedY hownY
  refine (muxD_bwp (by vlt) (by hallD) (by hallD)).step ?_
  intro out _ _ _ ⟨_,⟨_,_,_,_⟩,hout⟩
  refine (chainM_bwp hs _ (by hallD) (by hallDs)).step ?_
  intro appended _ _ _ ⟨_,⟨_,_,_,_⟩,happend⟩
  refine (muxD_bwp (by vlt) (by hallD) (by hallD)).step ?_
  intro post _ _ _ ⟨_,⟨_,_,_,_⟩,hpost⟩
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with m hm
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with x hx'
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with y hy'
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with gain hgain
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with u hux
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with v hvy
  bstep inc hi
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with j hj
  gread 14 header hh
  bstep more hmore
  bstep done hdone
  refine Partition.bwp_skip.step ?_
  intro _ _ _ _ _
  bstep three h3
  bstep five h5
  bstep go hgo
  bstep nextPtr hptr
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro w h
    simp only [DW.wires,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro r _ _ _ ⟨_,_,call,_⟩
  have called := call rfl
  rw [hi,show (w64 1).toNat = 1 by rfl] at hj
  have more_ : (V more.id).getLsbD 0 = decide ((V 0).toNat + 1 < (recAt mem (w64 14)).b.toNat) := by
    rw [hmore, maskOf_getLsbD_zero, hj, ← hh]
    rfl
  refine ⟨?_, ?_⟩
  · intro next_
    have yes : (V more.id).getLsbD 0 = true := by rw [more_,decide_eq_true next_]
    rw [hgo, ite_eq_left yes, h3, hptr] at called
    exact ⟨_,called,rfl,rfl,hj,rfl⟩
  rw [h2] at ho
  rw [h4] at hc
  rw [h6] at hf
  dsimp only [ScannedOrder]
  rw [← ha,← hw,← ho,← hc,← hf]
  constructor
  · intro clearing
    change V a.a.id = w64 2 at clearing
    have on_ : (V clear.id).getLsbD 0 = true := by simp [hclear,ht,clearing]
    have rules := demand on_
    rw [hFill,ite_eq_left on_] at rules lots
    have cost : (V price.id).toNat =
        (if V o.b.id = w64 2 then 0 else (V a.c.id).toNat) +
        (if V o.b.id = w64 1 then 0 else (V a.d.id).toNat) := by
      rw [hp,hx,hy]
      by_cases l : V o.b.id = w64 2 <;> by_cases r : V o.b.id = w64 1 <;>
        simp [hl,he₂,ht',hr,he₁,h1,hz,l,r,show w64 2 ≠ w64 1 by decide, show w64 1 ≠ w64 2 by decide, show (w64 0).toNat = 0 from rfl]
    rw [cost,hz] at rules
    exact ⟨lots,rules⟩
  · intro take hit
    change V a.a.id = w64 3 at take
    change V 0 = V a.b.id at hit
    apply dropped
    simp [hd,hn,he,hclear,ht,hit,take,w64]

theorem scan_order (hs : IsComp H Q sponge) {u : SRec} (run : BookSem book mem sponge u)
    (start : u.region = 3#64) (ok : u.status = 0#64) : NextRow mem sponge u.arg0 u.arg1 ∧ ScannedOrder mem u.arg0 u.arg1 := by
  cases run with
  | mk _ calls did children =>
    obtain ⟨src,member,id,len,rs,_,_,status,logs,replies⟩ := did
    have first : src = region 3 14 "scan" scan := by
      have at_ := id.trans start
      simp only [book,program,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim ((by decide : BitVec.ofNat 64 0 ≠ 3#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 1 ≠ 3#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 2 ≠ 3#64) at_)
      · rfl
      · exact False.elim ((by decide : BitVec.ofNat 64 4 ≠ 3#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 5 ≠ 3#64) at_)
    subst src
    change u.carry.length = 14 at len
    unfold region at status logs replies
    rw [← SemM.regionC_eq_regionCF] at status logs replies
    refine (SemM.evalSrcC_wp 3 "scan" 1 14 scan u.arg0 u.arg1 u.fuelIn u.carry len rs
      (fun _ lg => (∀ qr ∈ lg, EnvLogOk mem sponge (BookSem book mem sponge) qr) → NextRow mem sponge u.arg0 u.arg1 ∧ ScannedOrder mem u.arg0 u.arg1)
      (fun v e h0 h1 _ _ => ⟨fun hl hg hv ag st lg => by
        rw [← h0, ← h1]
        exact (scan_order_bwp (mem := mem) (V := v) (g := ⟨16⟩) (es := e) hs).hold hl hg hv ag st lg⟩)
      (status.trans ok)).2 ?_
    intro qr h
    refine ⟨replies qr h,fun c hc => children c ?_⟩
    rw [← logs]
    exact List.mem_filterMap.mpr ⟨qr,h,hc⟩

/-- From the actual dispatch, follow each successive eight-cell row
through the committed count, including the row taken on withdrawal. -/
theorem all_orders (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (start : r.region = 0#64) (ok : r.status = 0#64)
    (select : (w64 2).toNat ≤ (recAt mem (w64 22)).a.toNat)
    (j : Nat) (bound : j < (recAt mem (w64 14)).b.toNat) :
    ScannedOrder mem (w64 j) (w64 (38 + 8*j)) := by
  have reach : ∀ i < (recAt mem (w64 14)).b.toNat,
      ∃ u, BookSem book mem sponge u ∧ u.region = 3#64 ∧ u.status = 0#64 ∧
        u.arg0.toNat = i ∧ u.arg1 = w64 (38 + 8*i) := by
    intro i h
    induction i with
    | zero =>
      obtain ⟨_,_,_,a⟩ := (sound hs run start ok).1
      exact (dispatch_clearing hs a rfl rfl).2 select
    | succ i ih =>
      obtain ⟨u, sem, h3, good, ix, ptr⟩ := ih (by omega)
      obtain ⟨u', sem', h3', good', ix', ptr'⟩ := (scan_order hs sem h3 good).1 (by omega)
      refine ⟨u', sem', h3', good', by omega, ?_⟩
      rw [ptr',ptr,show 38 + 8 * (i + 1) = 38 + 8*i + 8 by omega]
      unfold w64
      simp only [BitVec.ofNat_add]
      try rfl
  obtain ⟨u, sem, h3, good, ix, ptr⟩ := reach j bound
  have row := (scan_order hs sem h3 good).2
  rw [ptr,show u.arg0 = w64 j by rw [← ix]; simp [w64]] at row
  exact row

#assert_std_axioms scan_order_bwp scan_order all_orders

end PanZk.Zkvm.GeneralVenueBook.Hall
