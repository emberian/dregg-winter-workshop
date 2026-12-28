-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputPosition
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputKeys

/-! Region 26 reads the same row again after a segment skip. Its output is a
pair of the row digest pointer and the count of changed account cells. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.SbpfChipletSound (Touched)
open PanZk.Zkvm.SbpfSparseSound (rowChain rowBlocks)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {H : Comp} {Q : Asked}

def isInputWord (t : Touched) := decide (t.addr >>> 32 = 4#64)
def wordPosition (t : Touched) := (t.addr &&& 0xffffffff#64) >>> 3
def Segment.width (s : Segment) := s.size &&& 0xffffffff#64
def Segment.isTail (s : Segment) := (s.size >>> 32).getLsbD 0
def Segment.offset (s : Segment) (t : Touched) := wordPosition t - s.start
def Segment.skip (s : Segment) (t : Touched) :=
  isInputWord t && decide (s.stop.toNat ≤ (wordPosition t).toNat)
def Segment.here (s : Segment) (t : Touched) :=
  isInputWord t && decide ((wordPosition t).toNat < s.stop.toNat)
def Segment.inside (s : Segment) (t : Touched) :=
  decide ((s.offset t).toNat < s.width.toNat) && s.here t
def Segment.counts (s : Segment) (t : Touched) := s.inside t && !s.isTail
def Segment.change (s : Segment) (t : Touched) := s.counts t && decide (t.before ≠ t.after)

def Segment.old (s : Segment) (mem : Heap) (t : Touched) : Word :=
  if s.inside t then (mem (s.ptr + s.offset t)).1
  else if s.here t then
    if s.width = 0#64 then s.ptr
    else if wordPosition t + 1#64 = s.stop then 0xffffffffffffffff#64 else 0#64
  else 0#64

structure CheckedWord (mem : Heap) (s : Segment) (t : Touched) : Prop where
  stay : s.skip t = false
  before : t.before = s.old mem t
  after : s.counts t = true → t.after = (mem (s.ptr + s.offset t)).2

/-- The segment cursor, with precisely one transition for each real call.
A skip keeps the row and count. A comparison consumes the row. -/
inductive TouchWalk (mem : Heap) : Word → List Touched → Nat → Prop
  | nil {seg} : TouchWalk mem seg [] 0
  | skip {seg t ts k} : (segmentAt mem seg).skip t = true →
      TouchWalk mem (seg + 2#64) (t :: ts) k → TouchWalk mem seg (t :: ts) k
  | read {seg t ts k} : CheckedWord mem (segmentAt mem seg) t →
      TouchWalk mem seg ts k →
      TouchWalk mem seg (t :: ts) (((segmentAt mem seg).change t).toNat + k)

def TouchSummary (H : Comp) (Q : Asked) (mem : Heap) (seg : Word) (i : Nat)
    (d : Dg) (cnt ret : Word) (rows : List Touched) : Prop :=
  dgToDig (recAt mem (mem ret).1) = rowChain (compToH H) i (dgToDig d) rows ∧
  (∀ b ∈ rowBlocks (compToH H) i (dgToDig d) rows, Q (digToDg b.1) (digToDg b.2)) ∧
  ∃ k, TouchWalk mem seg rows k ∧ (mem ret).2 = cnt + BitVec.ofNat 64 k

def TouchesOk (H : Comp) (Q : Asked) (mem : Heap) (i n : Word) (cs : List Word) (ret : Word) : Prop :=
  i.toNat < n.toNat →
    TouchSummary H Q mem (cs.getD 1 0#64) i.toNat (dgAt cs 2) (cs.getD 6 0#64) ret
      (dictRowsFrom mem (cs.getD 0 0#64) i.toNat (n.toNat - i.toNat))

private theorem touch_step {i n dict seg cnt ret : Word} {d : Dg}
    (t : Touched) (s : Segment) (ht : t = dictRowAt mem dict i.toNat) (hs : s = segmentAt mem seg)
    (old : s.skip t = false → t.before = s.old mem t)
    (new : s.counts t = true → t.after = (mem (s.ptr + s.offset t)).2)
    (hq : Q d ⟨t.addr, t.before, t.after, i⟩)
    (next :
      let i' := if s.skip t then i else i + 1#64
      let seg' := if s.skip t then seg + 2#64 else seg
      let d' := if s.skip t then d else H d ⟨t.addr, t.before, t.after, i⟩
      let c' := cnt - maskOf (s.change t)
      if i'.toNat < n.toNat then TouchesOk H Q mem i' n ([dict, seg'] ++ d'.words ++ [c']) ret
      else recAt mem (mem ret).1 = d' ∧ (mem ret).2 = c') :
    i.toNat < n.toNat →
    TouchSummary H Q mem seg i.toNat d cnt ret (dictRowsFrom mem dict i.toNat (n.toNat - i.toNat)) := by
  intro lt
  have add : (i + 1#64).toNat = i.toNat + 1 := by
    have := n.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have sub : n.toNat - i.toNat = n.toNat - (i.toNat + 1) + 1 := by omega
  have rows : dictRowsFrom mem dict i.toNat (n.toNat - i.toNat) =
      t :: dictRowsFrom mem dict (i.toNat + 1) (n.toNat - (i.toNat + 1)) := by
    rw [sub, dictRowsFrom, ht]
  by_cases skip : s.skip t = true
  · have miss : s.here t = false := by
      simp only [Segment.skip, Bool.and_eq_true, decide_eq_true_eq] at skip
      simp [Segment.here, Nat.not_lt.mpr skip.2]
    have same : s.change t = false := by simp [Segment.change, Segment.counts, Segment.inside, miss]
    simp only [skip, same, maskOf_false, BitVec.sub_zero, ↓reduceIte, lt] at next
    have rest : TouchSummary H Q mem (seg + 2#64) i.toNat d cnt ret
        (dictRowsFrom mem dict i.toNat (n.toNat - i.toNat)) := next lt
    rw [rows] at rest ⊢
    obtain ⟨a, b, k, walk, count⟩ := rest
    exact ⟨a, b, k, .skip (hs ▸ skip) walk, count⟩
  · have stay : s.skip t = false := by simpa using skip
    let d' := H d ⟨t.addr, t.before, t.after, i⟩
    let c' := cnt - maskOf (s.change t)
    have rest : TouchSummary H Q mem seg (i.toNat + 1) d' c' ret
        (dictRowsFrom mem dict (i.toNat + 1) (n.toNat - (i.toNat + 1))) := by
      simp only [stay, Bool.false_eq_true, ↓reduceIte] at next
      split at next
      · rename_i h
        rw [← add]
        exact next h
      · rename_i h
        rw [show n.toNat - (i.toNat + 1) = 0 by omega, dictRowsFrom]
        exact ⟨by rw [next.1]; rfl, by simp [rowBlocks], 0, .nil, by simpa [c'] using next.2⟩
    obtain ⟨a, b, k, walk, count⟩ := rest
    rw [rows]
    simp only [TouchSummary, rowChain, rowBlocks, SbpfSparseSound.rowBlock, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have checked : CheckedWord mem s t := ⟨stay, old stay, new⟩
    refine ⟨a, ?_, (s.change t).toNat + k, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hq
      · exact b x hx
    · subst s; exact .read checked walk
    · rw [count, BitVec.ofNat_add, ← BitVec.add_assoc]
      have inc : c' = cnt + BitVec.ofNat 64 (s.change t).toNat := by
        unfold c'
        cases s.change t
        · simp [maskOf]
        · change cnt - 0xffffffffffffffff#64 = cnt + 1#64
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
      rw [inc]

set_option maxHeartbeats 4000000 in
theorem touches_bwp (hs : IsComp H Q sponge) (ih : Provides CallOk 26 7 (TouchesOk H Q mem)) :
    RegionBWP mem sponge CallOk 7 touches (TouchesOk H Q mem) := by
  intro V es i n cs _ hi hn hv
  have vd : V 2 = cs.getD 0 0#64 := hv 0 (by decide)
  have vg : V 3 = cs.getD 1 0#64 := hv 1 (by decide)
  have vc : V 8 = cs.getD 6 0#64 := hv 6 (by decide)
  have vdig : (dwAt 4).v V = dgAt cs 2 :=
    Dg.ext (hv 2 (by decide)) (hv 3 (by decide)) (hv 4 (by decide)) (hv 5 (by decide))
  unfold touches arg0W arg1W carryInW k atCell
  simp only [sem_pure_bind]
  bstep z hz
  refine (bwp_dictionary (by wlt) (by wlt) rfl).step ?_
  intro ⟨addr, old, new⟩ _ _ _ ⟨_, ba, bo, bn, va, vo, vnew⟩
  dsimp only at ba bo bn va vo vnew ⊢
  let t : Touched := ⟨V addr.id, V old.id, V new.id⟩
  let s := segmentAt mem (V 3)
  have ht : t = dictRowAt mem (V 2) (V 0).toNat := by
    simp only [t, dictRowAt, va, vo, vnew, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bstep space hspace
  bstep four hfour
  bstep input hinput
  bstep mask hmask
  bstep low hlow
  bstep pos hpos
  refine (bwp_cellsM_val rfl 2 (by wlt)).step ?_
  intro l m _ _ ⟨_, bl, ll, vl⟩
  have b0 := idx_lt bl (by omega) 0
  have b1 := idx_lt bl (by omega) 1
  have b2 := idx_lt bl (by omega) 2
  have b3 := idx_lt bl (by omega) 3
  have v0 : V (idx l 0).id = s.start := by rw [idx_v (V := V) l (i := 0) (by omega), vl]; rfl
  have v1 : V (idx l 1).id = s.stop := by rw [idx_v (V := V) l (i := 1) (by omega), vl]; rfl
  have v2 : V (idx l 2).id = s.size := by rw [idx_v (V := V) l (i := 2) (by omega), vl]; rfl
  have v3 : V (idx l 3).id = s.ptr := by rw [idx_v (V := V) l (i := 3) (by omega), vl]; rfl
  refine (SemBWP.of_semWP (wp_leW (by wlt) (by wlt))).step ?_
  intro le _ _ _ ⟨_, _, _, hle⟩
  bstep skip hskip
  bstep lt hlt
  bstep here hhere
  bstep off hoff
  bstep mask' hmask'
  bstep size hsize
  bstep top htop
  bstep isTail htail
  refine (SemBWP.of_semWP (wp_isZeroW (by wlt))).step ?_
  intro single _ _ _ ⟨_, _, hsingle⟩
  bstep small hsmall
  bstep inside hinside
  bstep ptr hptr
  have inputEq : V input.id = maskOf (isInputWord t) := by rw [hinput, hspace, hfour]; rfl
  have posEq : V pos.id = wordPosition t := by rw [hpos, hlow, hmask]; rfl
  have sk : V skip.id = maskOf (s.skip t) := by
    rw [hskip, inputEq, hle, v1, posEq, SemVmRefine.maskOf_and]; rfl
  have her : V here.id = maskOf (s.here t) := by
    rw [hhere, inputEq, hlt, posEq, v1, SemVmRefine.maskOf_and]; rfl
  have ofs : V off.id = s.offset t := by rw [hoff, posEq, v0]; rfl
  have sz : V size.id = s.width := by rw [hsize, v2, hmask']; rfl
  have ins : V inside.id = maskOf (s.inside t) := by
    rw [hinside, hsmall, ofs, sz, her, SemVmRefine.maskOf_and]; rfl
  have tl : V isTail.id = maskOf s.isTail := by rw [htail, htop, v2]; rfl
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (bwp_consReadW (by wlt)).weaken ?_
  intro pair _ _ _ ⟨_, _, _, read, _⟩
  simp only [ins, maskOf_getLsbD_zero, Bool.true_and, W.toConsPtr, hptr, ofs, v3] at read
  bstep successor hsucc
  bstep ends hends
  bstep rent hrent
  bstep room hroom
  bstep fixed hfixed
  bstep elsewhere helse
  bstep want hwant
  bstep stay hstay
  bstep eq heq
  refine (bwp_impliesM rfl (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, check⟩
  bstep account hacc
  bstep counts hcounts
  bstep eq' heq'
  refine (bwp_impliesM rfl (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, check'⟩
  have countEq : V counts.id = maskOf (s.counts t) := by
    rw [hcounts, ins, hacc, tl, maskOf_not_eq, SemVmRefine.maskOf_and]; rfl
  have oldOk : s.skip t = false → t.before = s.old mem t := by
    intro h
    have e := check (by rw [hstay, sk, maskOf_not_eq, maskOf_getLsbD_zero, h]; rfl)
    rw [heq, maskOf_getLsbD_zero, decide_eq_true_eq] at e
    change V old.id = _
    rw [e, hwant, ins, maskOf_getLsbD_zero, Segment.old]
    split
    · exact (read ‹_›).1
    · rw [helse, her, BitVec.and_comm, maskOf_and_val]
      simp only [hfixed, hsingle,
        maskOf_getLsbD_zero, decide_eq_true_eq, sz, v3, hroom, hends, maskOf_getLsbD_zero,
        decide_eq_true_eq, hsucc, posEq, v1, hrent, hz]
  have newOk : s.counts t = true → t.after = (mem (s.ptr + s.offset t)).2 := by
    intro h
    have e := check' (by rw [countEq, maskOf_getLsbD_zero, h])
    rw [heq', maskOf_getLsbD_zero, decide_eq_true_eq] at e
    simp only [Segment.counts, Bool.and_eq_true] at h
    exact e.trans (read h.1).2
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro diff _ _ _ ⟨_, _, _, hdiff⟩
  bstep changed hchanged
  bstep counted hcounted
  bstep cnt hcnt
  bfrag hashD_bwp hs (dwAt_lt (by omega)) (by dlt) with digest hdigest
  refine (muxD_bwp (by wlt) (dwAt_lt (by omega)) (by dlt)).step ?_
  intro dig _ _ _ ⟨_, bd, hdig⟩
  bstep succI hsuccI
  bstep i' hi'
  bstep succS hsuccS
  bstep seg' hg'
  bstep more hmore
  bstep rid hrid
  have cntEq : V cnt.id = V 8 - maskOf (s.change t) := by
    simp only [hcnt, hcounted, countEq, hchanged, hdiff, SemVmRefine.maskOf_and,
      ne_eq, BitVec.xor_eq_zero_iff]
    rfl
  refine (bwp_inputNext (stop := fun v => recAt mem (mem v).1 = dig.v V ∧ (mem v).2 = V cnt.id)
    ih (by wlt) (by wlt) (by wlt) (by wlt) ?_ hrid rfl ?_).weaken ?_
  · obtain ⟨_, _, _, _⟩ := bd
    intro w hw
    simp [DW.wires] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wlt
  · intro _ _ _ _
    refine (allocD_bwp (by dlt)).step ?_
    intro p _ _ _ ⟨_, _, hp⟩
    refine (bwp_consAllocW (by wlt) (by wlt)).step ?_
    intro pair' _ _ _ ⟨_, _, hpair, _⟩
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun h => ?_⟩
    have on : (!(V more.id).getLsbD 0) = true := by rw [h]; rfl
    have both := hpair on
    dsimp only [W.fromConsPtr, W.fromHashPtr] at both ⊢
    rw [both]
    exact ⟨hp on, rfl⟩
  · intro ret _ _ _ h
    unfold TouchesOk
    rw [← hi, ← hn, ← vd, ← vg, ← vc, ← vdig]
    refine touch_step t s ht rfl oldOk newOk hdigest.2 ?_
    change (if (V more.id).getLsbD 0 then
      TouchesOk H Q mem (V i'.id) (V 1) ([V 2, V seg'.id] ++ (dig.v V).words ++ [V cnt.id]) (V ret.id)
      else recAt mem (mem (V ret.id)).1 = dig.v V ∧ (mem (V ret.id)).2 = V cnt.id) at h
    simp only [hmore, hi', hg', sk, maskOf_getLsbD_zero, decide_eq_true_eq,
      hsuccI, hsuccS, hdig, hdigest.1, cntEq] at h
    exact h

#assert_std_axioms touches_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
