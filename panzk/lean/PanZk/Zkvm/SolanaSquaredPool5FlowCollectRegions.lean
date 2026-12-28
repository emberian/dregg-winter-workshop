-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowCollect
import PanZk.Zkvm.SolanaSquaredPool5LegLemmas
import PanZk.Pool.PackedTable

/-! What the three regions of `Pool5FlowCollect` over the waiting orders say of an accepted run. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowCollect

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentMachine (machineBook ids has_of)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.SolanaSquared.Pool5Leg hiding entryId entryProg book abi emit frontAt postAt anchorsAt proofAt transitionM book_ids installed checks
open PanZk.Pool

set_option autoImplicit false

/-- The hash of the table of waiting orders. -/
abbrev join (P : Permutation) : D50 → D50 → D50 := pair P 27

/-- The `d` nodes at `fp`. -/
def slotsAt (mem : Heap) : Word → Nat → List D50
  | _, 0 => []
  | fp, d + 1 => readD50 mem fp :: slotsAt mem (fp + 4#64) d

theorem slotsAt_length (mem : Heap) : ∀ (d : Nat) (fp : Word), (slotsAt mem fp d).length = d
  | 0, _ => rfl
  | d + 1, _ => congrArg (· + 1) (slotsAt_length mem d _)

def Pushed (P : Permutation) : RegionContract := fun mem a b cs _ =>
  slotsAt mem b (cs.getD 0 0#64).toNat =
    if cs.getD 2 0#64 = 0#64 then slotsAt mem a (cs.getD 0 0#64).toNat
    else PackedTable.push (join P) zeroD50 (cs.getD 0 0#64).toNat (cs.getD 1 0#64).toNat (Pool5Leg.carried cs 3) (slotsAt mem a (cs.getD 0 0#64).toNat)

def Finished (P : Permutation) : RegionContract := fun mem fp rem cs ret =>
  returned mem ret = PackedTable.finish (join P) zeroD50 rem.toNat (cs.getD 0 0#64).toNat (slotsAt mem fp rem.toNat) (Pool5Leg.carried cs 1) (Pool5Leg.carried cs 8)

/-- The entries that a walk went over, and the two frontiers after it. -/
def Walked (P : Permutation) : RegionContract := fun mem _ left cs ret =>
  ∃ l : List D50, l.length = left.toNat ∧ (∀ y ∈ l, y ≠ zeroD50) ∧ (l = [] ∨ 0 < (cs.getD 0 0#64).toNat) ∧
    slotsAt mem (mem ret).1 pendingDepth =
      PackedTable.pushAll (join P) zeroD50 pendingDepth (cs.getD 0 0#64).toNat l (slotsAt mem (cs.getD 1 0#64) pendingDepth) ∧
    slotsAt mem (mem ret).2 pendingDepth =
      PackedTable.pushAll (join P) zeroD50 pendingDepth ((cs.getD 0 0#64).toNat - 1) l (slotsAt mem (cs.getD 2 0#64) pendingDepth)

def checks (P : Permutation) : BookContracts book := fun r =>
  if r = pendingPushId then Pushed P else if r = pendingFinalizeId then Finished P else if r = pendingSuffixId then Walked P else fun _ _ _ _ _ => True

theorem checks_push (P : Permutation) : checks P pendingPushId = Pushed P := rfl
theorem checks_finalize (P : Permutation) : checks P pendingFinalizeId = Finished P := rfl
theorem checks_suffix (P : Permutation) : checks P pendingSuffixId = Walked P := rfl

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}

theorem carried_at {m : Nat} {cs : List Word} (hc : ∀ i < m, V (2 + i) = cs.getD i 0#64) {i : Nat} (lt : i + 6 < m) :
    (nodeAt (2 + i)).val V = Pool5Leg.carried cs i := by
  simp only [Node.val, nodeAt, dwAt, Pool5Leg.carried, Nat.add_assoc]
  simp only [hc _ (show i < m by omega), hc _ (show i + 1 < m by omega), hc _ (show i + 2 < m by omega),
    hc _ (show i + 3 < m by omega), hc _ (show i + 4 < m by omega), hc _ (show i + 5 < m by omega), hc _ lt]
  rfl

/-- One more leaf, by a slot and what the call on the slots above says. -/
theorem push_step {mem : Heap} {a b rem idx act act' : Word} {c next : D50} (hr : rem ≠ 0#64)
    (new : readD50 mem b = if (decide (act ≠ 0#64) && idx.getLsbD 0) = true then zeroD50 else if (decide (act ≠ 0#64) && !idx.getLsbD 0) = true then c else readD50 mem a)
    (hn : next = if (decide (act ≠ 0#64) && idx.getLsbD 0) = true then join P (readD50 mem a) c else c)
    (ha : act' = if (decide (act ≠ 0#64) && idx.getLsbD 0) = true then 1#64 else 0#64)
    (call : slotsAt mem (b + 4#64) (rem - 1#64).toNat =
      if act' = 0#64 then slotsAt mem (a + 4#64) (rem - 1#64).toNat
      else PackedTable.push (join P) zeroD50 (rem - 1#64).toNat (idx >>> 1).toNat next (slotsAt mem (a + 4#64) (rem - 1#64).toNat)) :
    slotsAt mem b rem.toNat =
      if act = 0#64 then slotsAt mem a rem.toNat else PackedTable.push (join P) zeroD50 rem.toNat idx.toNat c (slotsAt mem a rem.toNat) := by
  obtain ⟨j, e, e'⟩ := step_down hr
  rw [e'] at call
  rw [e, slotsAt, slotsAt, new, call, half]
  by_cases h : act = 0#64
  · subst ha
    simp [h]
  · have t : decide (act ≠ 0#64) = true := by simp [h]
    have one : (1#64 : Word) ≠ 0#64 := by decide
    cases b0 : idx.getLsbD 0
    · have odd : ¬ idx.toNat % 2 = 1 := by rw [odd_bit] at b0; simpa using b0
      subst ha
      simp only [t, b0, Bool.and_false, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, ite_eq_right h, PackedTable.push,
        ite_eq_right odd, List.tail_cons]
    · have odd : idx.toNat % 2 = 1 := by rw [odd_bit] at b0; simpa using b0
      subst ha hn
      simp only [t, b0, Bool.and_true, ite_true, ite_eq_right h, ite_eq_right one, PackedTable.push, ite_eq_left odd, List.headD_cons, List.tail_cons]

set_option maxHeartbeats 4000000 in
theorem push_region (hp : IsPerm P sponge) :
    RegionSatisfiesContract book sponge (checks P) (SemM.regionC pendingPushId "flow_collect_push" 1 10 pendingPushProg) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a b cs hcs V es₁ e0 e1 hc
  have h2 : V 2 = _ := hc 0 (by decide)
  have h3 : V 3 = _ := hc 1 (by decide)
  have h4 : V 4 = _ := hc 2 (by decide)
  have h5 : (nodeAt 5).val V = Pool5Leg.carried cs 3 := carried_at (i := 3) hc (by decide)
  clear hc hcs
  rw [checks_push]
  unfold pendingPushProg k
  bstep a₀ ha₀
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro a₁ _ _ _ ⟨_, _, _, _, ha₁⟩
  bstep zero hz
  bstep more hm
  bstep safe hs
  bstep p hpp
  refine (readNode_bwp (by omega)).step ?_
  intro old _ _ _ ⟨_, bo, co, ho⟩
  bstep q hq
  refine (readNode_bwp (by omega)).step ?_
  intro new _ _ _ ⟨_, bn, cn, hn⟩
  bstep act hact
  bstep bit hbit
  bstep joins hj
  bstep nb hnb
  bstep stays hst
  refine (selectM_bwp (by omega) (by nodeBound) (bo.mono (by omega))).step ?_
  intro kept _ _ _ ⟨_, bk, hk⟩
  have zv : Node.val V ⟨⟨zero, zero, zero, zero⟩, zero, zero, zero⟩ = zeroD50 := by simp [Node.val, hz, zeroD50]
  refine (selectM_bwp (by omega) ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩ bk).step ?_
  intro want _ _ _ ⟨_, bw, hw⟩
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (sameNode_bwp (bn.mono (by omega)) (bw.mono (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, same⟩
  refine (pairM_bwp hp _ (bo.mono (by omega)) (by nodeBound)).step ?_
  intro merged _ _ _ ⟨_, bm, hmg, _⟩
  refine (selectM_bwp (by omega) bm (by nodeBound)).step ?_
  intro next _ _ _ ⟨_, bx, hx⟩
  bstep one h1
  bstep act' ha'
  bstep rem' hr'
  bstep idx' hi'
  bstep a' haa
  bstep b' hbb
  bstep pid hpid
  have ⟨⟨_, _, _, _⟩, _, _, _⟩ := bx
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).weaken ?_
  · intro x hx
    simp only [Pool5Leg.limbs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro _ _ _ _ ⟨_, _, call, _⟩
  refine .pure fun _ _ _ => ?_
  unfold Pushed
  rw [← h2, ← h3, ← h4, ← h5]
  by_cases h : V 2 = 0#64
  · simp [h, slotsAt, PackedTable.push]
  have on : (true && (V more.id).getLsbD 0) = true := by rw [hm, maskOf_getLsbD_zero]; simp [h]
  have bj : (V joins.id).getLsbD 0 = (decide (V 4 ≠ 0#64) && (V 3).getLsbD 0) := by
    rw [hj, hact, hbit]; simp only [BitVec.getLsbD_and, maskOf_getLsbD_zero]
  have bs : (V stays.id).getLsbD 0 = (decide (V 4 ≠ 0#64) && !(V 3).getLsbD 0) := by
    rw [hst, hact, hnb, hbit, maskOf_not_eq]; simp only [BitVec.getLsbD_and, maskOf_getLsbD_zero]
  rw [hm, maskOf_getLsbD_zero] at hpp hq
  simp only [ne_eq, h, not_false_eq_true, decide_true, ite_true] at hpp hq
  rw [hpp, ha₀.2, e0] at ho
  rw [hq, ha₁, e1] at hn
  have c := call on rfl
  dsimp only at c
  rw [hpid, show (BitVec.ofNat 64 pendingPushId).toNat = pendingPushId from rfl, checks_push] at c
  unfold Pushed at c
  change slotsAt mem (V b'.id) (V rem'.id).toNat = if V act'.id = 0#64 then slotsAt mem (V a'.id) (V rem'.id).toNat
    else PackedTable.push (join P) zeroD50 (V rem'.id).toNat (V idx'.id).toNat (next.val V) (slotsAt mem (V a'.id) (V rem'.id).toNat) at c
  rw [hr', h1, hi', haa, hbb, ha₀.2, ha₁, e0, e1] at c
  refine push_step (P := P) (next := next.val V) (act' := V act'.id) h ?_ ?_ ?_ c
  · rw [← hn, same on, hw, zv, hk, bj, bs, ho]
  · rw [hx, hmg, bj, ho]
  · rw [ha', bj, h1, hz]

set_option maxHeartbeats 4000000 in
theorem finalize_region (hp : IsPerm P sponge) :
    RegionSatisfiesContract book sponge (checks P) (SemM.regionC pendingFinalizeId "flow_collect_finalize" 1 15 pendingFinalizeProg) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a b cs hcs V es₁ e0 e1 hc
  have h2 : V 2 = _ := hc 0 (by decide)
  have h3 : (nodeAt 3).val V = Pool5Leg.carried cs 1 := carried_at (i := 1) hc (by decide)
  have h10 : (nodeAt 10).val V = Pool5Leg.carried cs 8 := carried_at (i := 8) hc (by decide)
  clear hc hcs
  rw [checks_finalize]
  unfold pendingFinalizeProg k
  bstep a₀ ha₀
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro a₁ _ _ _ ⟨_, _, _, _, ha₁⟩
  bstep zero hz
  bstep more hm
  bstep safe hs
  bstep p hpp
  refine (readNode_bwp (by omega)).step ?_
  intro slot _ _ _ ⟨_, bo, co, ho⟩
  bstep bit hbit
  refine (pairM_bwp hp _ (bo.mono (by omega)) (by nodeBound)).step ?_
  intro l _ _ _ ⟨_, bl, hl, _⟩
  refine (pairM_bwp hp _ (by nodeBound) (by nodeBound)).step ?_
  intro r _ _ _ ⟨_, br, hr, _⟩
  refine (selectM_bwp (by omega) (bl.mono (by omega)) br).step ?_
  intro acc _ _ _ ⟨_, ba, hacc⟩
  refine (pairM_bwp hp _ (by nodeBound) (by nodeBound)).step ?_
  intro emp _ _ _ ⟨_, be, hemp, _⟩
  bstep fp' hf'
  bstep one h1
  bstep rem' hr'
  bstep idx' hi'
  bstep pid hpid
  have ⟨⟨_, _, _, _⟩, _, _, _⟩ := ba
  have ⟨⟨_, _, _, _⟩, _, _, _⟩ := be
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).weaken ?_
  · intro x hx
    simp only [Pool5Leg.limbs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro nxt _ _ _ ⟨_, _, call, _⟩
  bstep last hla
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (allocD_bwp (by dsimp only [nodeAt, dwAt]; dlt)).step ?_
  intro lo _ _ _ ⟨_, _, el⟩
  refine (allocD_bwp (by dsimp only [nodeAt]; dlt)).step ?_
  intro hi _ _ _ ⟨_, _, er⟩
  refine (bwp_consAllocW (by wlt) (by wlt)).weaken ?_
  intro e _ _ _ ⟨_, _, ee, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, eo⟩
  rw [ha₁, e1] at hm hr'
  rw [hm, maskOf_getLsbD_zero] at eo hpp
  unfold Finished
  rw [eo, ← h2, ← h3, ← h10]
  by_cases h : b = 0#64
  · have on : (true && (V last.id).getLsbD 0) = true := by rw [hla, hm, maskOf_not_eq, maskOf_getLsbD_zero]; simp [h]
    simp only [ne_eq, h, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    show Pool5Leg.returned mem (V e.id) = (nodeAt 3).val V
    unfold Pool5Leg.returned
    rw [ee on]
    dsimp only [W.fromHashPtr]
    rw [el on, er on]
    rfl
  · have on : (true && (V more.id).getLsbD 0) = true := by rw [hm, maskOf_getLsbD_zero]; simp [h]
    have c := call on rfl
    dsimp only at c
    rw [hpid, show (BitVec.ofNat 64 pendingFinalizeId).toNat = pendingFinalizeId from rfl, checks_finalize] at c
    unfold Finished at c
    change Pool5Leg.returned mem (V nxt.id) = PackedTable.finish (join P) zeroD50 (V rem'.id).toNat (V idx'.id).toNat
      (slotsAt mem (V fp'.id) (V rem'.id).toNat) (acc.val V) (emp.val V) at c
    simp only [ne_eq, h, not_false_eq_true, decide_true, ite_true] at hpp ⊢
    obtain ⟨j, d1, d2⟩ := step_down h
    rw [hr', h1, d2, hi', hf', ha₀.2, e0, hacc, hl, hr, hemp, hbit, maskOf_getLsbD_zero, ho, hpp, ha₀.2, e0] at c
    rw [c, d1, slotsAt, PackedTable.finish, List.headD_cons, List.tail_cons,
      show (V (⟨2⟩ : Wire).id >>> (1 : UInt8).toNat).toNat = (V 2).toNat / 2 from half _, odd_bit]
    simp only [decide_eq_true_eq]

theorem presentM_bwp {x : Node} {gv : Bool} (hx : x.Lt n) :
    SemBWP mem sponge C V g gv n es (presentM x) (fun _ m _ => n ≤ m ∧ (gv = true → x.val V ≠ zeroD50)) := by
  obtain ⟨⟨_, _, _, _⟩, _, _, _⟩ := hx
  unfold presentM
  bstep ab h1
  bstep cd h2
  bstep ef h3
  bstep abcd h4
  bstep efg h5
  bstep all h6
  bstep ne h7
  refine (SemBWP.of_semWP (wp_requireW (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, h⟩
  refine ⟨by omega, fun t e => ?_⟩
  have h := h t
  simp only [Node.val, zeroD50, D50.mk.injEq] at e
  obtain ⟨a, b, c, d, i, j, l⟩ := e
  rw [h7, h6, h4, h5, h1, h2, h3, a, b, c, d, i, j, l] at h
  exact absurd h (by decide)

set_option maxHeartbeats 4000000 in
theorem suffix_region :
    RegionSatisfiesContract book sponge (checks P) (SemM.regionC pendingSuffixId "flow_collect_suffix" 1 3 pendingSuffixProg) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a b cs hcs V es₁ e0 e1 hc
  have h2 : V 2 = _ := hc 0 (by decide)
  have h3 : V 3 = _ := hc 1 (by decide)
  have h4 : V 4 = _ := hc 2 (by decide)
  clear hc hcs
  rw [checks_suffix]
  unfold pendingSuffixProg k
  bstep a₀ ha₀
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro a₁ _ _ _ ⟨_, _, _, _, ha₁⟩
  bstep zero hz
  bstep more hm
  bstep safe hs
  bstep p hpp
  refine (readNode_bwp (by omega)).step ?_
  intro leaf _ _ _ ⟨_, bl, _, _⟩
  bstep r4 hr4
  bstep k30 hk30
  bstep q hq
  bstep fps hfps
  bstep one h1
  bstep depth hd
  bstep before hbe
  bstep after haf
  bstep rest hre
  bstep rec' hrec
  bstep cap hcap
  bstep push hpush
  bstep self hself
  have ⟨⟨_, _, _, _⟩, _, _, _⟩ := bl
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (presentM_bwp (bl.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, there⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, pos⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, lt⟩
  refine (bwp_callW (by omega) (by wlt) (by omega) ?_).step ?_
  · intro x hx
    simp only [Pool5Leg.limbs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> wlt
  intro _ _ _ _ ⟨_, _, call1, _⟩
  refine (bwp_callW (by omega) (by wlt) (by omega) ?_).step ?_
  · intro x hx
    simp only [Pool5Leg.limbs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> wlt
  intro _ _ _ _ ⟨_, _, call2, _⟩
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).weaken ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl <;> omega
  intro nxt _ _ _ ⟨_, _, call3, _⟩
  bstep last hla
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (bwp_consAllocW (by wlt) (by wlt)).weaken ?_
  intro e _ _ _ ⟨_, _, ee, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, eo⟩
  rw [ha₁, e1] at hm hre
  rw [hm, maskOf_getLsbD_zero] at eo
  unfold Walked
  rw [eo, ← h2, ← h3, ← h4]
  by_cases h : b = 0#64
  · have on : (true && (V last.id).getLsbD 0) = true := by rw [hla, hm, maskOf_not_eq, maskOf_getLsbD_zero]; simp [h]
    simp only [ne_eq, h, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    have e2 : mem (V e.fromConsPtr.id) = (V 3, V 4) := ee on
    rw [e2]
    exact ⟨[], rfl, (fun _ m => nomatch m), .inl rfl, rfl, rfl⟩
  · have on : (true && (V more.id).getLsbD 0) = true := by rw [hm, maskOf_getLsbD_zero]; simp [h]
    simp only [ne_eq, h, not_false_eq_true, decide_true, ite_true]
    have c1 := call1 on rfl
    have c2 := call2 on rfl
    have c3 := call3 on rfl
    dsimp only at c1 c2 c3
    rw [hpush, show (BitVec.ofNat 64 pendingPushId).toNat = pendingPushId from rfl, checks_push] at c1 c2
    rw [hself, show (BitVec.ofNat 64 pendingSuffixId).toNat = pendingSuffixId from rfl, checks_suffix] at c3
    unfold Pushed at c1 c2
    unfold Walked at c3
    change slotsAt mem (V fps.1.id) (V depth.id).toNat = if V one.id = 0#64 then _
      else PackedTable.push (join P) zeroD50 (V depth.id).toNat (V 2).toNat (leaf.val V) (slotsAt mem (V 3) (V depth.id).toNat) at c1
    change slotsAt mem (V fps.2.id) (V depth.id).toNat = if V one.id = 0#64 then _
      else PackedTable.push (join P) zeroD50 (V depth.id).toNat (V before.id).toNat (leaf.val V) (slotsAt mem (V 4) (V depth.id).toNat) at c2
    rw [hd, h1, show (BitVec.ofNat 64 pendingDepth).toNat = pendingDepth from rfl, ite_eq_right (by decide)] at c1 c2
    obtain ⟨l, len, real, _, x1, x2⟩ := c3
    change l.length = (V rest.id).toNat at len
    change slotsAt mem (mem (V nxt.id)).1 pendingDepth = PackedTable.pushAll (join P) zeroD50 pendingDepth (V after.id).toNat l (slotsAt mem (V fps.1.id) pendingDepth) at x1
    change slotsAt mem (mem (V nxt.id)).2 pendingDepth = PackedTable.pushAll (join P) zeroD50 pendingDepth ((V after.id).toNat - 1) l (slotsAt mem (V fps.2.id) pendingDepth) at x2
    have pos := pos on
    have lt := lt on
    rw [hz] at pos
    rw [hcap] at lt
    have pos : 0 < (V 2).toNat := pos
    have lt : (V 2).toNat < 2 ^ 24 := lt
    have up : (V after.id).toNat = (V 2).toNat + 1 := by
      rw [haf]; show (V 2 + 1#64).toNat = _; rw [BitVec.toNat_add]; show ((V 2).toNat + 1) % 2 ^ 64 = _; omega
    have dn : (V before.id).toNat = (V 2).toNat - 1 := by
      rw [hbe, h1]
      obtain ⟨j, d1, d2⟩ := step_down (n := V 2) (fun z => by rw [z] at pos; exact absurd pos (by decide))
      show (V 2 - 1#64).toNat = _
      omega
    obtain ⟨j, d1, d2⟩ := step_down h
    rw [hre, h1, d2] at len
    refine ⟨leaf.val V :: l, by rw [List.length_cons, len, d1], List.forall_mem_cons.2 ⟨there on, real⟩, .inr pos, ?_, ?_⟩
    · rw [x1, up, c1]; rfl
    · rw [x2, up, c2, dn, show (V 2).toNat + 1 - 1 = (V 2).toNat - 1 + 1 by omega]; rfl

/-- What the calls of the entry say. -/
structure Regions (P : Permutation) (mem : Heap) (C : SRec → Prop) : Prop where
  push : ∀ r, C r → r.region = BitVec.ofNat 64 pendingPushId → r.status = 0#64 → Pushed P mem r.arg0 r.arg1 r.carry r.ret
  finish : ∀ r, C r → r.region = BitVec.ofNat 64 pendingFinalizeId → r.status = 0#64 → Finished P mem r.arg0 r.arg1 r.carry r.ret
  walk : ∀ r, C r → r.region = BitVec.ofNat 64 pendingSuffixId → r.status = 0#64 → Walked P mem r.arg0 r.arg1 r.carry r.ret

theorem finalizeFrontierM_bwp (rs : Regions P mem C) {fp count : Wire} (hf : fp.id < n) (hc : count.id < n) :
    SemBWP mem sponge C V g true n es (finalizeFrontierM fp count) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      o.val V = PackedTable.finish (join P) zeroD50 pendingDepth (V count.id).toNat (slotsAt mem (V fp.id) pendingDepth) zeroD50 zeroD50) := by
  unfold finalizeFrontierM k
  bstep z hz
  bstep fid hfid
  bstep depth hd
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).step ?_
  · intro x hx
    simp only [Pool5Leg.limbs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro ptr _ _ _ ⟨_, _, call, _⟩
  bstep lr hlr
  refine (readD_bwp (by wlt)).step ?_
  intro lo _ _ _ ⟨_, ll, hl⟩
  refine (readD_bwp (by wlt)).step ?_
  intro hi _ _ _ ⟨_, lh, hh⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨ll.mono (by omega), lh.a, lh.b, lh.c⟩, ?_⟩
  have c := rs.finish _ (call rfl) hfid rfl
  unfold Finished at c
  have ret : (Node.mk lo hi.a hi.b hi.c).val V = Pool5Leg.returned mem (V ptr.id) := by
    have e1 : lo.v V = recAt mem (mem (V ptr.id)).1 := by rw [hl rfl, hlr.1]; rfl
    have e2 : hi.v V = recAt mem (mem (V ptr.id)).2 := by rw [hh rfl, hlr.2]; rfl
    simp only [Node.val, Pool5Leg.returned, ← congrArg Dg.a e1, ← congrArg Dg.b e1, ← congrArg Dg.c e1, ← congrArg Dg.d e1,
      ← congrArg Dg.a e2, ← congrArg Dg.b e2, ← congrArg Dg.c e2]
    rfl
  rw [ret, c]
  show PackedTable.finish _ _ (V depth.id).toNat (V count.id).toNat (slotsAt mem (V fp.id) (V depth.id).toNat)
    ⟨V z.id, V z.id, V z.id, V z.id, V z.id, V z.id, V z.id⟩ ⟨V z.id, V z.id, V z.id, V z.id, V z.id, V z.id, V z.id⟩ = _
  rw [hz, hd]
  rfl

/-- **What `takeM` establishes**: some frontier with the entry and `later` more entries, none of them zero, gives the root before, and with the later ones alone the root after.
`PackedTable.take_sound` says what that is for the table under the root before. -/
def Taken (P : Permutation) (at_ later : Word) (leaf whole rest : D50) (some_ : Word) : Prop :=
  ∃ slots l : List D50, slots.length = pendingDepth ∧ l.length = later.toNat ∧ leaf ≠ zeroD50 ∧ (∀ y ∈ l, y ≠ zeroD50) ∧
    at_.toNat + (l.length + 1) < 2 ^ pendingDepth ∧
    PackedTable.ran (join P) zeroD50 pendingDepth at_.toNat slots (leaf :: l) = whole ∧
    rest = PackedTable.ran (join P) zeroD50 pendingDepth at_.toNat slots l ∧
    some_ = if at_.toNat + l.length = 0 then 0#64 else 1#64

set_option maxHeartbeats 2000000 in
theorem takeM_bwp (rs : Regions P mem C) {before with_ walk at_ later : Wire} {leaf whole : Node} (hb : before.id < n) (hw : with_.id < n) (hk : walk.id < n)
    (ha : at_.id < n) (hl : later.id < n) (hx : leaf.Lt n) (hy : whole.Lt n) :
    SemBWP mem sponge C V g true n es (takeM before with_ walk at_ later leaf whole) (fun o m _ => n ≤ m ∧ o.1.Lt m ∧ o.2.id < m ∧
      Taken P (V at_.id) (V later.id) (leaf.val V) (whole.val V) (o.1.val V) (V o.2.id)) := by
  unfold takeM k
  refine (presentM_bwp hx).step ?_
  intro _ _ _ _ ⟨_, there⟩
  bstep zero hz
  bstep one h1
  bstep cap hcap
  bstep u1 lt1
  bstep u2 lt2
  bstep left hle
  bstep all hal
  bstep u3 lt3
  bstep depth hd
  bstep pid hpid
  obtain ⟨⟨_, _, _, _⟩, _, _, _⟩ := id hx
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).step ?_
  · intro x hx
    simp only [Pool5Leg.limbs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro _ _ _ _ ⟨_, _, call1, _⟩
  bstep after haf
  bstep wid hwid
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).step ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl <;> omega
  intro ptr _ _ _ ⟨_, _, call2, _⟩
  bstep fps hf
  refine (finalizeFrontierM_bwp rs (by omega) (by omega)).step ?_
  intro pre _ _ _ ⟨_, bp, hp⟩
  refine (sameNode_bwp bp (hy.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, same⟩
  refine (finalizeFrontierM_bwp rs (by omega) (by omega)).step ?_
  intro rest _ _ _ ⟨_, br, hr⟩
  bstep ne hne
  bstep some_ hs
  refine .pure fun _ _ _ => ⟨by omega, br.mono (by omega), by dsimp only; omega, ?_⟩
  have c1 := rs.push _ (call1 rfl) hpid rfl
  have c2 := rs.walk _ (call2 rfl) hwid rfl
  unfold Pushed at c1
  unfold Walked at c2
  change slotsAt mem (V with_.id) (V depth.id).toNat = if V one.id = 0#64 then _
    else PackedTable.push (join P) zeroD50 (V depth.id).toNat (V at_.id).toNat (leaf.val V) (slotsAt mem (V before.id) (V depth.id).toNat) at c1
  rw [hd, h1, show (BitVec.ofNat 64 pendingDepth).toNat = pendingDepth from rfl, ite_eq_right (by decide)] at c1
  obtain ⟨l, len, real, _, x1, x2⟩ := c2
  change l.length = (V later.id).toNat at len
  change slotsAt mem (mem (V ptr.id)).1 pendingDepth = PackedTable.pushAll (join P) zeroD50 pendingDepth (V after.id).toNat l (slotsAt mem (V with_.id) pendingDepth) at x1
  change slotsAt mem (mem (V ptr.id)).2 pendingDepth = PackedTable.pushAll (join P) zeroD50 pendingDepth ((V after.id).toNat - 1) l (slotsAt mem (V before.id) pendingDepth) at x2
  have capv : (V cap.id).toNat = 2 ^ 24 := by rw [hcap]; rfl
  rw [capv] at lt1 lt2 lt3
  have aft : (V after.id).toNat = (V at_.id).toNat + 1 := by
    rw [haf]; show (V at_.id + 1#64).toNat = _; rw [BitVec.toNat_add]; show ((V at_.id).toNat + 1) % 2 ^ 64 = _; omega
  have lef : (V left.id).toNat = (V at_.id).toNat + (V later.id).toNat := by rw [hle, BitVec.toNat_add]; omega
  have allv : (V all.id).toNat = (V at_.id).toNat + (V later.id).toNat + 1 := by
    rw [hal]; show (V left.id + 1#64).toNat = _; rw [BitVec.toNat_add]; show ((V left.id).toNat + 1) % 2 ^ 64 = _; omega
  have f1 : V fps.1.id = (mem (V ptr.id)).1 := hf.1
  have f2 : V fps.2.id = (mem (V ptr.id)).2 := hf.2
  refine ⟨slotsAt mem (V before.id) pendingDepth, l, slotsAt_length mem _ _, len, there rfl, real, ?_, ?_, ?_, ?_⟩
  · show _ < 2 ^ 24; omega
  · rw [← same rfl, hp, f1, x1, c1, allv, aft, PackedTable.ran, List.length_cons, len, ← Nat.add_assoc]; rfl
  · show rest.val V = _
    rw [hr, f2, x2, lef, aft, PackedTable.ran, len, Nat.add_sub_cancel]
  · show V some_.id = _
    rw [hs, hne, maskOf_getLsbD_zero, h1, hz, len, ← lef]
    by_cases e : V left.id = 0#64
    · simp [e]
    · have : (V left.id).toNat ≠ 0 := fun h => e (BitVec.eq_of_toNat_eq h)
      simp [e, this]

#assert_std_axioms push_region finalize_region suffix_region takeM_bwp

end PanZk.Zkvm.SolanaSquared.Pool5FlowCollect
