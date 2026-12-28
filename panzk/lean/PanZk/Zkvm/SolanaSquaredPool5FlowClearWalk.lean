-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearBatch

/-! The ordered verifier's recursive region. Recover every actual call,
including its returned digest. Allocation pointers and fuel are local
to the trace. The parent reads the same digest from the packed row. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.Pool5Leg
open PanZk.Zkvm.TransparentMachine (has_of)

set_option autoImplicit false

structure Context where
  slot : Word
  count : Word
  scope : Dg
  venue : Dg
  desc : Dg

def Context.words (x : Context) (prev : Dg) :=
  [x.slot, x.count] ++ x.scope.words ++ x.venue.words ++ x.desc.words ++ prev.words

def rowWords (mem : Heap) (x : Context) (p : Word) (prev : Dg) :=
  [(mem p).1, (mem p).2, x.slot, (mem (p + 1#64)).1, x.count, BitVec.ofNat 64 anchorBase] ++
  x.scope.words ++ x.venue.words ++ (recAt mem (p + 2#64)).words ++ x.desc.words ++ prev.words

def item (mem : Heap) (x : Context) (p : Word) (prev : Dg) (fuel ptr rest : Word) : SRec :=
  ⟨9, 0, 0, fuel, ptr, rest, 0, rowWords mem x p prev⟩

def walkCall (C : SRec → Prop) (x : Context) (p left : Word) (prev : Dg) (ret : Word) :=
  ∃ fuel rest, C ⟨11, p, left, fuel, ret, rest, 0, x.words prev⟩

def WalkStep (mem : Heap) (C : SRec → Prop) (x : Context) (p left : Word) (prev : Dg) (ret : Word) :=
  0 < left.toNat ∧ (mem (p + 1#64)).2 = 0#64 ∧
  (∃ fuel ptr rest, C (item mem x p prev fuel ptr rest) ∧ recAt mem ptr = recAt mem (p + 4#64)) ∧
  if left - 1#64 = 0#64 then ret = p + 4#64
  else walkCall C x (p + 666#64) (left - 1#64) (recAt mem (p + 4#64)) ret

variable {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask}
  {n : Nat} {es : ESt} {C : SRec → Prop} {x : Context} {p left ret : Word} {prev : Dg}

/-- Use both arguments in addition to the carried words. -/
private theorem acceptedArgs {b : SemBook} {id cost width : Nat} {name : String} {prog : SemM Wire}
    {Post : Word → Prop} {r : SRec}
    (inst : TransparentMachine.Installed b id (SemM.regionC id name cost width prog)) (run : BookSem b mem sponge r)
    (rid : r.region = BitVec.ofNat 64 id) (ok : r.status = 0#64)
    (h : ∀ (V : Nat → Word) (es : ESt), V 0 = r.arg0 → V 1 = r.arg1 →
      (∀ i < width, V (2 + i) = r.carry.getD i 0#64) →
      SemBWP mem sponge (BookSem b mem sponge) V ⟨2 + width⟩ true (3 + width) es prog
        (fun o _ _ => Post (V o.id))) : Post r.ret := by
  cases run with
  | mk _ calls runs hcalls =>
    obtain ⟨src, hsrc, hreg, len, rs, hret, _, hst, hfilt, hlog⟩ := runs
    obtain rfl := inst.unique src hsrc (hreg.trans rid)
    have hnc : (SemM.regionC id name cost width prog).ncarry = width := by
      rw [(semRegionC_no_slots id name cost width prog).1]
    rw [hnc] at len
    rw [← hret]
    refine (SemM.evalSrcC_wp id name cost width prog r.arg0 r.arg1 r.fuelIn r.carry len rs
      (fun result log => (∀ qr ∈ log, EnvLogOk mem sponge (BookSem b mem sponge) qr) → Post result)
      (fun vv ee a0 a1 carry _ => ⟨fun l gg bb aa ss oo => (h vv ee a0 a1 carry).hold l gg bb aa ss oo⟩)
      (hst.trans ok)).2 ?_
    intro qr hqr
    refine ⟨hlog qr hqr, fun c hc => hcalls c ?_⟩
    rw [← hfilt]
    exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩

private def contextV (V : Nat → Word) : Context :=
  ⟨V 2, V 3, (dwAt 4).v V, (dwAt 8).v V, (dwAt 12).v V⟩

set_option maxHeartbeats 3000000 in
private theorem walk_bwp (hn : 20 ≤ n) :
    SemBWP mem sponge C V g true n es walkProg (fun r _ _ =>
      WalkStep mem C (contextV V) (V 0) (V 1) ((dwAt 16).v V) (V r.id)) := by
  unfold walkProg k
  bstep ptr hptr
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro l _ _ _ ⟨_, _, _, _, hl⟩
  bstep zero hz
  bstep pos hpos
  bstep be hbe
  bstep p1 hp1
  bstep ir hir
  bstep good hgood
  bstep p2 hp2
  refine (readD_bwp (by omega)).step ?_
  intro ct _ _ _ ⟨_, hct, ect⟩
  bstep anc ha
  bstep spend hsp
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).step ?_
  · obtain ⟨_, _, _, _⟩ := id hct
    simp only [List.forall_mem_cons, DW.wires, dwAt, List.cons_append, List.nil_append, List.not_mem_nil,
      false_implies, implies_true, and_true]
    repeat' first | apply And.intro | omega
  intro answer _ _ _ ⟨_, _, call, _⟩
  bstep here hhere
  refine (readD_bwp (by omega)).step ?_
  intro digest _ _ _ ⟨_, hd, ed⟩
  bfrag readD_bwp (by omega) with returned er
  refine (sameD_bwp (by dlt) (hd.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, same⟩
  bstep one h1
  bstep rest hrest
  bstep next hnext
  bstep more hm
  bstep rid hrid
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).weaken ?_
  · obtain ⟨_, _, _, _⟩ := hd
    simp only [List.forall_mem_cons, DW.wires, dwAt, List.cons_append, List.nil_append, List.not_mem_nil,
      false_implies, implies_true, and_true]
    repeat' first | apply And.intro | omega
  intro last _ _ _ ⟨_, _, tail, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro result _ _ _ ⟨_, _, _, resultEq⟩
  have bound : 0 < (V 1).toNat := by simpa [hl, hz] using hpos
  have h0 := hptr.2
  have e1 : V be.1.id = (mem (V 0)).1 := by rw [hbe.1]; dsimp only [W.toConsPtr]; rw [h0]
  have e2 : V be.2.id = (mem (V 0)).2 := by rw [hbe.2]; dsimp only [W.toConsPtr]; rw [h0]
  have e3 : V ir.1.id = (mem (V 0 + 1#64)).1 := by rw [hir.1]; dsimp only [W.toConsPtr]; rw [hp1,h0]
  have e4 : (mem (V 0 + 1#64)).2 = 0#64 := by
    rw [hir.2] at hgood
    dsimp only [W.toConsPtr] at hgood
    rwa [hp1, h0, hz] at hgood
  replace ect := ect rfl
  rw [hp2, h0] at ect
  replace ed := ed rfl
  rw [hhere, h0] at ed
  have oneCall := call rfl
  have wm : ∀ w : DW, w.wires.map (fun t => V t.id) = (w.v V).words := fun _ => rfl
  simp only [hsp, hz, List.map_append, wm, List.map_cons, List.map_nil, e1, e2, e3, ha, ect] at oneCall
  refine ⟨bound, e4, ⟨_, _, _, oneCall, er.symm.trans ((same rfl).trans ed)⟩, ?_⟩
  rw [hm, maskOf_getLsbD_zero, hrest, h1, hl] at resultEq tail
  rw [resultEq]
  split
  · rename_i z
    simp [z, hhere, h0]
  · rename_i nz
    have t := tail (by simp [nz])
    simp only [hrid, hnext, h0, List.map_append, wm, List.map_cons, List.map_nil, ed] at t
    simp only [nz, ne_eq, not_false_eq_true, decide_true, ite_true]
    exact ⟨_, _, t⟩

theorem walk_step (run : walkCall (BookSem spendBook mem sponge) x p left prev ret) :
    WalkStep mem (BookSem spendBook mem sponge) x p left prev ret := by
  obtain ⟨a,b,h⟩ := run
  refine acceptedArgs (Post := WalkStep mem (BookSem spendBook mem sponge) x p left prev)
    (prog := walkProg) (cost := 1) (width := 18) (name := "flow_orders_walk")
    (has_of spendBook 12 (by decide) spend_ids walkId walkRegion rfl) h rfl rfl ?_
  intro V es e0 e1 hc
  have hx : contextV V = x := by
    cases x
    simp only [contextV, DW.v, dwAt]
    rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), hc 4 (by decide), hc 5 (by decide),
      hc 6 (by decide), hc 7 (by decide), hc 8 (by decide), hc 9 (by decide), hc 10 (by decide),
      hc 11 (by decide), hc 12 (by decide), hc 13 (by decide)]
    rfl
  have hp : (dwAt 16).v V = prev := by
    simp only [DW.v, dwAt]
    rw [hc 14 (by decide), hc 15 (by decide), hc 16 (by decide), hc 17 (by decide)]
    rfl
  have step := walk_bwp (V := V) (mem := mem) (C := BookSem spendBook mem sponge)
    (sponge := sponge) (g := ⟨20⟩) (n := 21) (es := es) (by decide)
  rw [hx, hp, e0, e1] at step
  exact step

/-- Only the digest at the return address is used after verification.
The packed representation omits the trace's fuel and allocation addresses. -/
def rowsAt (mem : Heap) (x : Context) : Nat → Word → Dg → List SRec
  | 0, _, _ => []
  | n+1, p, prev =>
    item mem x p prev 0 (p + 4) 0 ::
      rowsAt mem x n (p + 666) (recAt mem (p + 4))

structure Agrees (mem : Heap) (r t : SRec) : Prop where
  region : r.region = t.region
  status : r.status = t.status
  carry : r.carry = t.carry
  answer : recAt mem r.ret = recAt mem t.ret

open PanZk.Pool.SwapClear (Each)

def endDigest (mem : Heap) (x : Context) (p : Word) (prev : Dg) (n : Nat) :=
  (rowsAt mem x n p prev).foldl (fun _ r => recAt mem r.ret) prev

theorem walk_records (run : walkCall (BookSem spendBook mem sponge) x p left prev ret) :
    ∃ rs, Each (Agrees mem) rs (rowsAt mem x left.toNat p prev) ∧
      (∀ r ∈ rs, BookSem spendBook mem sponge r) ∧
      recAt mem ret = endDigest mem x p prev left.toNat := by
  generalize hn : left.toNat = n
  induction n generalizing left prev ret p with
  | zero =>
    have pos := (walk_step run).1
    omega
  | succ n ih =>
    obtain ⟨pos, _, ⟨a, ptr, b, actual, he⟩, step⟩ := walk_step run
    have hr : (left - 1#64).toNat = n := by
      obtain ⟨m, hm, e⟩ := step_down (n := left) (by intro z; simp [z] at pos)
      exact e.trans (Nat.succ.inj (hm.symm.trans hn))
    rw [rowsAt]
    unfold endDigest
    rw [rowsAt, List.foldl_cons]
    let r := item mem x p prev a ptr b
    have agrees : Agrees mem r (item mem x p prev 0 (p + 4) 0) := ⟨rfl, rfl, rfl, he⟩
    split at step
    · rename_i done
      have : n = 0 := by rw [← hr, done]; rfl
      rw [this]
      exact ⟨[r], .cons agrees .nil, List.forall_mem_cons.mpr ⟨actual, by simp⟩, by rw [step]; rfl⟩
    · obtain ⟨rs, pairs, runs, eq⟩ := ih step hr
      exact ⟨r :: rs, .cons agrees pairs, List.forall_mem_cons.mpr ⟨actual, runs⟩, eq⟩

#assert_std_axioms walk_step walk_records

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
