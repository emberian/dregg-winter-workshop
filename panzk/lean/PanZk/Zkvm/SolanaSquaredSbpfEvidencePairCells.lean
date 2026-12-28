-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairBook
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountRead
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputAccounting

/-! The private pair's three physical tables. Region 48 compares each data
word across all three tables, independently counting each physical write
and each net change. The middle word must already have clean padding. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

def MatchCell (x y z : Word × Word) : Prop :=
  x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2

def linkedCell (mem : Heap) (a b net j : Word) :=
  MatchCell (mem (a+j)) (mem (b+j)) (mem (net+j))

set_option maxHeartbeats 800000 in
theorem triple_bwp {a b net j : Wire}
    (ha : a.id < n) (hb : b.id < n) (hn : net.id < n) (hj : j.id < n) :
    SemBWP mem sponge C V g true n es (triple a b net j)
      (fun r m _ => n ≤ m ∧ r.1.id < m ∧ r.2.1.id < m ∧ r.2.2.id < m ∧
        V r.1.id = (mem (V a.id + V j.id)).1 ∧ V r.2.1.id = (mem (V a.id + V j.id)).2 ∧
        V r.2.2.id = (mem (V b.id + V j.id)).2 ∧
        linkedCell mem (V a.id) (V b.id) (V net.id) (V j.id)) := by
  unfold triple
  bstep pa epa
  accRead x y hxy
  bstep pb epb
  accRead m u hmu
  bstep pn epn
  accRead old last hol
  refine (bwp_sameL_eq (xs := [x,y,u]) (ys := [old,m,last]) rfl (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) .nil)))
    (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) .nil))) rfl).step ?_
  intro _ _ _ _ ⟨_, eq⟩
  rw [epa] at hxy
  rw [epb] at hmu
  rw [epn] at hol
  simp only [vs, List.map_cons, List.map_nil, List.cons.injEq, and_true, hxy.1, hxy.2,
    hmu.1, hmu.2, hol.1, hol.2] at eq
  exact .pure fun _ _ _ => ⟨by omega, by wlt, by wlt, by wlt, hxy.1, hxy.2, hmu.2, eq⟩

def change (x y : Word) : Word := w64 (decide (y ≠ x)).toNat

theorem countChange_bwp {c x y : Wire} (hc : c.id < n) (hx : x.id < n) (hy : y.id < n) :
    SemBWP mem sponge C V g true n es (countChange c x y)
      (fun r m _ => n ≤ m ∧ r.id < m ∧ V r.id = V c.id + change (V x.id) (V y.id)) := by
  unfold countChange
  bone (wp_xorW hx hy) with w ew
  bstep ne ene
  refine (SemBWP.of_semWP (wp_subW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_,bd,_,eq⟩
  refine ⟨by omega,bd,?_⟩
  dsimp only at eq
  rw [eq, ene, ew, BitVec.xor_comm, countBit]
  simp only [change, ne_eq, BitVec.xor_eq_zero_iff]

def addSpan (mem : Heap) (p : Word) (off size : Nat) (c : Word) :=
  c + w64 (differentCells mem (p + w64 off) size)

def countSpan (mem : Heap) (a b net : Word) (off size : Nat) (ca cb cn : Word) : Dg :=
  ⟨addSpan mem a off size ca, addSpan mem b off size cb, addSpan mem net off size cn, 0#64⟩

theorem span_step (mem : Heap) (p : Word) (off size : Nat) (c : Word) :
    addSpan mem p off (size+1) c = addSpan mem p (off+1) size
      (c + change (mem (p + w64 off)).1 (mem (p + w64 off)).2) := by
  unfold addSpan
  rw [Nat.add_comm size 1, differentCells_add, differentCells_succ _ _ 0,
    show differentCells mem (p + w64 off) 0 = 0 from rfl, Nat.zero_add,
    MlDsaBook.w64_add, ← BitVec.add_assoc, MlDsaBook.w64_add, BitVec.add_assoc p]
  simp only [cellDiff, show w64 0 = 0#64 from rfl, BitVec.add_zero, change]

def DataCell (mem : Heap) (a b net len own : Word) (k : Nat) : Prop :=
  let j := w64 (11+k)
  linkedCell mem a b net j ∧
  (own.getLsbD 0 = false → (mem (a+j)).1 = (mem (a+j)).2 ∧ (mem (a+j)).2 = (mem (b+j)).2) ∧
  (len.toNat < 8*(k+1) → (mem (a+j)).2.toNat < (byteShlSpec 1#64 len).toNat)

def DataTail (mem : Heap) (a b net own len : Word) (k : Nat) (ca cb cn : Word) (ret : Word) : Prop :=
  let stop := (len.toNat + 7) / 8
  (∀ j, k ≤ j → j < stop → DataCell mem a b net len own j) ∧
  recAt mem ret = countSpan mem a b net (11+k) (stop-k) ca cb cn

def DataOk (mem : Heap) (j len : Word) (cs : List Word) (ret : Word) : Prop :=
  len.toNat < 2^23 → 8 * j.toNat < len.toNat →
    DataTail mem (cs.getD 0 0#64) (cs.getD 1 0#64) (cs.getD 2 0#64) (cs.getD 3 0#64)
      len j.toNat (cs.getD 4 0#64) (cs.getD 5 0#64) (cs.getD 6 0#64) ret

private theorem extend {a b net own len ca cb cn ret : Word} {k : Nat}
    (step : DataCell mem a b net len own k) (lt : 8*k < len.toNat)
    (rest : DataTail mem a b net own len (k+1)
      (ca + change (mem (a + w64 (11+k))).1 (mem (a + w64 (11+k))).2)
      (cb + change (mem (a + w64 (11+k))).2 (mem (b + w64 (11+k))).2)
      (cn + change (mem (a + w64 (11+k))).1 (mem (b + w64 (11+k))).2) ret) :
    DataTail mem a b net own len k ca cb cn ret := by
  refine ⟨fun j hj h => ?_, ?_⟩
  · by_cases eq : j = k
    · rw [eq]; exact step
    exact rest.1 j (by omega) h
  · obtain ⟨old,mid,last⟩ := step.1
    rw [show (len.toNat+7)/8-k = ((len.toNat+7)/8-(k+1))+1 by omega, countSpan,
      span_step, span_step, span_step, ← old, ← mid, ← last]
    exact rest.2

private theorem next_values {j len : Word} (small : len.toNat < 2^23) (lt : 8*j.toNat < len.toNat) :
    (j + 1#64).toNat = j.toNat + 1 ∧ ((j + 1#64) <<< 3).toNat = 8*(j.toNat+1) := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 2400000 in
theorem dataWords_bwp (ih : Provides C 48 7 (DataOk mem)) :
    RegionBWP mem sponge C 7 dataWords (DataOk mem) := by
  intro V es j len cs _ hj hl hv
  unfold dataWords arg0W arg1W carryInW atCell k
  simp only [sem_pure_bind]
  bstep off voff
  refine (triple_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro ⟨x,y,u⟩ _ _ _ ⟨_,bx,by',bu,vx,vy,vu,link⟩
  dsimp only at bx by' bu vx vy vu link ⊢
  bstep other eo
  bstep xy exy
  bstep yu eyu
  bstep same esame
  accImp perm
  bfrag countChange_bwp (by wlt) (by wlt) (by wlt) with ca eca
  bfrag countChange_bwp (by wlt) (by wlt) (by wlt) with cb ecb
  bfrag countChange_bwp (by wlt) (by wlt) (by wlt) with cn ecn
  bstep next enext
  bstep bytes ebytes
  bstep partial_ ep
  bstep one eone
  bfrag bwp_byteShl (by wlt) (by wlt) with limit elim
  bstep fits ef
  accImp pad
  bstep more emore
  bstep rid erid
  have offEq : V off.id = w64 (11+j.toNat) := by
    rw [voff,hj,MlDsaBook.w64_add,w64_of,BitVec.add_comm]; rfl
  rw [offEq] at vx vy vu link
  rw [enext,hj,show (3 : UInt8).toNat = 3 from rfl] at ebytes
  rw [hj] at enext
  have step (small : len.toNat < 2^23) (lt : 8*j.toNat < len.toNat) :
      DataCell mem (V 2) (V 3) (V 4) len (V 5) j.toNat := by
    refine ⟨link, ?_, ?_⟩
    · simp only [eo,esame,exy,eyu,BitVec.getLsbD_not,BitVec.getLsbD_and,
        maskOf_getLsbD_zero, Bool.and_eq_true, decide_eq_true_eq, vx, vy, vu] at perm
      simpa using perm
    · have size := (next_values small lt).2
      simp only [ep,ef,elim,eone,hl,ebytes,vy,maskOf_getLsbD_zero,decide_eq_true_eq] at pad
      rw [size] at pad
      exact pad
  refine (bwp_inputNext (stop := fun r => recAt mem r = ⟨V ca.id,V cb.id,V cn.id,0#64⟩)
    ih (by wlt) (by wlt) (by wlt) (by wlt) ?_ erid rfl ?_).weaken ?_
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wlt
  · intro _ _ _ _
    bstep z ez
    bfrag allocD_bwp (by dlt) with ptr vp
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun no => ?_⟩
    have eq := vp (by rw [no]; rfl)
    dsimp only [W.fromHashPtr]
    rw [eq]
    simp only [DW.v, ez]
  · intro ret _ _ _ result small lt
    obtain ⟨nj,nb⟩ := next_values small lt
    simp only [emore,maskOf_getLsbD_zero,decide_eq_true_eq,ebytes,hl,nb,enext] at result
    have h : DataTail mem (V 2) (V 3) (V 4) (V 5) len (j.toNat+1)
        (V ca.id) (V cb.id) (V cn.id) (V ret.id) := by
      split at result
      · rw [← nj]
        exact result small (by rw [nj]; assumption)
      · rename_i end_
        refine ⟨fun _ _ _ => by omega, ?_⟩
        rw [show (len.toNat + 7) / 8 - (j.toNat+1) = 0 by omega]
        simpa [countSpan,addSpan,differentCells,w64] using result
    rw [eca,ecb,ecn,vx,vy,vu] at h
    have done_ := extend (step small lt) lt h
    rw [← hv 0 (by decide), ← hv 1 (by decide), ← hv 2 (by decide), ← hv 3 (by decide),
      ← hv 4 (by decide), ← hv 5 (by decide), ← hv 6 (by decide)]
    exact done_

#assert_std_axioms triple_bwp countChange_bwp dataWords_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook
